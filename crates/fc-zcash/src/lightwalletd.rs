//! Zero-dependency Zcash `lightwalletd` gRPC client (`cash.z.wallet.sdk.rpc.CompactTxStreamer`)
//! over `curl --http2`, including a minimal Protobuf wire encoder/decoder and 5-byte gRPC frame codec.

use std::fmt;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use fc_boundary::Hash32;

use crate::ExpiryStateMachine;

/// Default live Zcash Testnet `lightwalletd` gRPC endpoint.
pub const DEFAULT_TESTNET_LIGHTWALLETD_ENDPOINT: &str = "https://testnet.zec.rocks:443";

/// Default Zcash Testnet transparent address used for live RPC sanity checks when
/// `ZCASH_TESTNET_TADDR` is not configured.
pub const DEFAULT_TESTNET_PROBE_TADDR: &str = "tmBGb33VZpK97YJrRjvzSzfvbkvheCkqUiR";

/// Upper bound on a single unary gRPC message payload (32 MiB).
pub const MAX_GRPC_MESSAGE_BYTES: usize = 32 * 1024 * 1024;

const WIRE_VARINT: u8 = 0;
const WIRE_FIXED64: u8 = 1;
const WIRE_LEN: u8 = 2;
const WIRE_FIXED32: u8 = 5;

static HEADER_DUMP_SEQ: AtomicU64 = AtomicU64::new(0);

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LightdError {
    InvalidGrpcFrame(String),
    ProtobufDecode(String),
    Transport(String),
    HttpStatus { status: u16, message: String },
    GrpcStatus { code: i32, message: String },
    HeightOverflow(u64),
}

impl fmt::Display for LightdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LightdError::InvalidGrpcFrame(msg) => write!(f, "invalid gRPC frame: {msg}"),
            LightdError::ProtobufDecode(msg) => write!(f, "protobuf decode error: {msg}"),
            LightdError::Transport(msg) => write!(f, "gRPC curl transport error: {msg}"),
            LightdError::HttpStatus { status, message } => {
                write!(f, "HTTP status {status}: {message}")
            }
            LightdError::GrpcStatus { code, message } => {
                write!(f, "gRPC status {code}: {message}")
            }
            LightdError::HeightOverflow(h) => {
                write!(f, "chain height {h} overflows u32 ExpiryStateMachine height")
            }
        }
    }
}

impl std::error::Error for LightdError {}

// ============================================================================
// Minimal Protobuf Wire Codec & gRPC 5-Byte Frame Codec
// ============================================================================

/// Encode an unsigned 64-bit integer as a base-128 Protobuf varint.
pub fn encode_varint(out: &mut Vec<u8>, mut val: u64) {
    while val >= 0x80 {
        out.push(((val as u8) & 0x7F) | 0x80);
        val >>= 7;
    }
    out.push(val as u8);
}

/// Decode a base-128 Protobuf varint (up to 64 bits / 10 bytes).
pub fn decode_varint(bytes: &[u8], cursor: &mut usize) -> Result<u64, LightdError> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    for i in 0..10 {
        if *cursor >= bytes.len() {
            return Err(LightdError::ProtobufDecode(
                "unexpected EOF while reading varint".into(),
            ));
        }
        let b = bytes[*cursor];
        *cursor += 1;
        if i == 9 && b > 0x01 {
            return Err(LightdError::ProtobufDecode(
                "varint overflow (> 64 bits)".into(),
            ));
        }
        result |= ((b & 0x7F) as u64) << shift;
        if (b & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err(LightdError::ProtobufDecode("unterminated varint".into()))
}

/// Encode a Protobuf field key `(field_number << 3) | wire_type`.
pub fn encode_tag(out: &mut Vec<u8>, field_number: u32, wire_type: u8) {
    encode_varint(out, ((field_number as u64) << 3) | (wire_type as u64));
}

/// Encode a non-default (`!= 0`) proto3 varint field.
pub fn encode_varint_field(out: &mut Vec<u8>, field_number: u32, val: u64) {
    if val != 0 {
        encode_tag(out, field_number, WIRE_VARINT);
        encode_varint(out, val);
    }
}

/// Encode a non-empty proto3 length-delimited (`bytes` / `string` / nested message) field.
pub fn encode_bytes_field(out: &mut Vec<u8>, field_number: u32, data: &[u8]) {
    if !data.is_empty() {
        encode_tag(out, field_number, WIRE_LEN);
        encode_varint(out, data.len() as u64);
        out.extend_from_slice(data);
    }
}

/// Parsed Protobuf wire value for zero-allocation field iteration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProtoField<'a> {
    Varint(u64),
    Fixed64([u8; 8]),
    Bytes(&'a [u8]),
    Fixed32([u8; 4]),
}

/// Read the next `(field_number, ProtoField)` from a Protobuf message buffer,
/// returning `Ok(None)` at clean EOF.
pub fn next_proto_field<'a>(
    bytes: &'a [u8],
    cursor: &mut usize,
) -> Result<Option<(u32, ProtoField<'a>)>, LightdError> {
    if *cursor >= bytes.len() {
        return Ok(None);
    }
    let tag = decode_varint(bytes, cursor)?;
    let field_number = u32::try_from(tag >> 3)
        .map_err(|_| LightdError::ProtobufDecode("field number overflow".into()))?;
    if field_number == 0 {
        return Err(LightdError::ProtobufDecode(
            "invalid field number 0".into(),
        ));
    }
    let wire_type = (tag & 0x07) as u8;
    match wire_type {
        WIRE_VARINT => {
            let v = decode_varint(bytes, cursor)?;
            Ok(Some((field_number, ProtoField::Varint(v))))
        }
        WIRE_FIXED64 => {
            if *cursor + 8 > bytes.len() {
                return Err(LightdError::ProtobufDecode(
                    "unexpected EOF in fixed64 field".into(),
                ));
            }
            let mut arr = [0u8; 8];
            arr.copy_from_slice(&bytes[*cursor..*cursor + 8]);
            *cursor += 8;
            Ok(Some((field_number, ProtoField::Fixed64(arr))))
        }
        WIRE_LEN => {
            let len_u64 = decode_varint(bytes, cursor)?;
            let remaining = bytes.len() - *cursor;
            if len_u64 > remaining as u64 {
                return Err(LightdError::ProtobufDecode(format!(
                    "length-delimited field length {len_u64} exceeds remaining {remaining} bytes"
                )));
            }
            let len = len_u64 as usize;
            let slice = &bytes[*cursor..*cursor + len];
            *cursor += len;
            Ok(Some((field_number, ProtoField::Bytes(slice))))
        }
        WIRE_FIXED32 => {
            if *cursor + 4 > bytes.len() {
                return Err(LightdError::ProtobufDecode(
                    "unexpected EOF in fixed32 field".into(),
                ));
            }
            let mut arr = [0u8; 4];
            arr.copy_from_slice(&bytes[*cursor..*cursor + 4]);
            *cursor += 4;
            Ok(Some((field_number, ProtoField::Fixed32(arr))))
        }
        other => Err(LightdError::ProtobufDecode(format!(
            "unsupported protobuf wire type {other} for field {field_number}"
        ))),
    }
}

fn decode_utf8(bytes: &[u8], field_name: &str) -> Result<String, LightdError> {
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|_| LightdError::ProtobufDecode(format!("invalid UTF-8 in `{field_name}`")))
}

/// Encode a Protobuf message payload into an uncompressed gRPC 5-byte length-prefixed frame:
/// `[0x00, len_be_u32 (4 bytes), msg...]`.
pub fn encode_grpc_frame(msg: &[u8]) -> Result<Vec<u8>, LightdError> {
    if msg.len() > MAX_GRPC_MESSAGE_BYTES {
        return Err(LightdError::InvalidGrpcFrame(format!(
            "message size {} exceeds MAX_GRPC_MESSAGE_BYTES ({MAX_GRPC_MESSAGE_BYTES})",
            msg.len()
        )));
    }
    let len_u32 = u32::try_from(msg.len())
        .map_err(|_| LightdError::InvalidGrpcFrame("message length overflows u32".into()))?;
    let mut frame = Vec::with_capacity(5 + msg.len());
    frame.push(0x00);
    frame.extend_from_slice(&len_u32.to_be_bytes());
    frame.extend_from_slice(msg);
    Ok(frame)
}

/// Decode an uncompressed gRPC 5-byte length-prefixed frame (`[0x00, len_be_u32, msg...]`).
pub fn decode_grpc_frame(frame: &[u8]) -> Result<&[u8], LightdError> {
    if frame.len() < 5 {
        return Err(LightdError::InvalidGrpcFrame(format!(
            "frame shorter than 5-byte gRPC header ({} bytes)",
            frame.len()
        )));
    }
    if frame[0] != 0x00 {
        return Err(LightdError::InvalidGrpcFrame(format!(
            "compressed gRPC frames unsupported (flag 0x{:02x})",
            frame[0]
        )));
    }
    let msg_len = u32::from_be_bytes([frame[1], frame[2], frame[3], frame[4]]) as usize;
    if msg_len > MAX_GRPC_MESSAGE_BYTES {
        return Err(LightdError::InvalidGrpcFrame(format!(
            "declared gRPC payload {msg_len} exceeds limit {MAX_GRPC_MESSAGE_BYTES}"
        )));
    }
    if frame.len() != 5 + msg_len {
        return Err(LightdError::InvalidGrpcFrame(format!(
            "declared gRPC payload length {msg_len} does not match actual payload {} bytes",
            frame.len() - 5
        )));
    }
    Ok(&frame[5..])
}

// ============================================================================
// `cash.z.wallet.sdk.rpc` Message Types
// ============================================================================

/// Server metadata returned by `CompactTxStreamer/GetLightdInfo`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LightdInfo {
    pub version: String,
    pub vendor: String,
    pub taddr_support: bool,
    pub chain_name: String,
    pub sapling_activation_height: u64,
    pub consensus_branch_id: String,
    pub block_height: u64,
    pub estimated_height: u64,
    pub zcashd_subversion: String,
}

impl LightdInfo {
    pub fn encode_proto(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_bytes_field(&mut out, 1, self.version.as_bytes());
        encode_bytes_field(&mut out, 2, self.vendor.as_bytes());
        encode_varint_field(&mut out, 3, u64::from(self.taddr_support));
        encode_bytes_field(&mut out, 4, self.chain_name.as_bytes());
        encode_varint_field(&mut out, 5, self.sapling_activation_height);
        encode_bytes_field(&mut out, 6, self.consensus_branch_id.as_bytes());
        encode_varint_field(&mut out, 7, self.block_height);
        encode_varint_field(&mut out, 12, self.estimated_height);
        encode_bytes_field(&mut out, 14, self.zcashd_subversion.as_bytes());
        out
    }

    pub fn decode_proto(bytes: &[u8]) -> Result<Self, LightdError> {
        let mut cur = 0;
        let mut info = Self::default();
        while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
            match (field, val) {
                (1, ProtoField::Bytes(b)) => info.version = decode_utf8(b, "LightdInfo.version")?,
                (2, ProtoField::Bytes(b)) => info.vendor = decode_utf8(b, "LightdInfo.vendor")?,
                (3, ProtoField::Varint(v)) => info.taddr_support = v != 0,
                (4, ProtoField::Bytes(b)) => {
                    info.chain_name = decode_utf8(b, "LightdInfo.chain_name")?;
                }
                (5, ProtoField::Varint(v)) => info.sapling_activation_height = v,
                (6, ProtoField::Bytes(b)) => {
                    info.consensus_branch_id =
                        decode_utf8(b, "LightdInfo.consensus_branch_id")?;
                }
                (7, ProtoField::Varint(v)) => info.block_height = v,
                (12, ProtoField::Varint(v)) => info.estimated_height = v,
                (14, ProtoField::Bytes(b)) => {
                    info.zcashd_subversion = decode_utf8(b, "LightdInfo.zcashd_subversion")?;
                }
                (1 | 2 | 3 | 4 | 5 | 6 | 7 | 12 | 14, _) => {
                    return Err(LightdError::ProtobufDecode(format!(
                        "unexpected wire type for LightdInfo field {field}"
                    )));
                }
                _ => {}
            }
        }
        Ok(info)
    }
}

/// Block identifier (`BlockID` in `service.proto`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlockId {
    pub height: u64,
    pub hash: Vec<u8>,
}

impl BlockId {
    pub fn encode_proto(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_varint_field(&mut out, 1, self.height);
        encode_bytes_field(&mut out, 2, &self.hash);
        out
    }

    pub fn decode_proto(bytes: &[u8]) -> Result<Self, LightdError> {
        let mut cur = 0;
        let mut id = Self::default();
        while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
            match (field, val) {
                (1, ProtoField::Varint(v)) => id.height = v,
                (2, ProtoField::Bytes(b)) => id.hash = b.to_vec(),
                (1 | 2, _) => {
                    return Err(LightdError::ProtobufDecode(format!(
                        "unexpected wire type for BlockID field {field}"
                    )));
                }
                _ => {}
            }
        }
        Ok(id)
    }
}

/// Decoded summary of a `CompactBlock` returned by `CompactTxStreamer/GetBlock` / `GetBlockRange`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CompactBlockSummary {
    pub height: u64,
    pub hash: Vec<u8>,
    pub prev_hash: Vec<u8>,
    pub time: u32,
    pub vtx_count: usize,
    pub sapling_output_count: usize,
    pub orchard_action_count: usize,
    pub tx_hashes: Vec<Vec<u8>>,
}

impl CompactBlockSummary {
    pub fn decode_proto(bytes: &[u8]) -> Result<Self, LightdError> {
        let mut cur = 0;
        let mut blk = Self::default();
        while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
            match (field, val) {
                (2, ProtoField::Varint(v)) => blk.height = v,
                (3, ProtoField::Bytes(b)) => blk.hash = b.to_vec(),
                (4, ProtoField::Bytes(b)) => blk.prev_hash = b.to_vec(),
                (5, ProtoField::Varint(v)) => blk.time = v as u32,
                (7, ProtoField::Bytes(sub)) => {
                    blk.vtx_count += 1;
                    let mut sub_cur = 0;
                    let mut tx_hash = Vec::new();
                    while let Some((tx_field, tx_val)) = next_proto_field(sub, &mut sub_cur)? {
                        match (tx_field, tx_val) {
                            (2, ProtoField::Bytes(h)) => tx_hash = h.to_vec(),
                            (2, _) => {
                                return Err(LightdError::ProtobufDecode(
                                    "unexpected wire type for CompactTx.hash".into(),
                                ));
                            }
                            (5, ProtoField::Bytes(_)) => blk.sapling_output_count += 1,
                            // Standard `CompactTx.actions` is field 6; Zakura NU8 uses field 9.
                            (6 | 9, ProtoField::Bytes(_)) => blk.orchard_action_count += 1,
                            _ => {}
                        }
                    }
                    if !tx_hash.is_empty() {
                        blk.tx_hashes.push(tx_hash);
                    }
                }
                (2 | 3 | 4 | 5 | 7, _) => {
                    return Err(LightdError::ProtobufDecode(format!(
                        "unexpected wire type for CompactBlock field {field}"
                    )));
                }
                _ => {}
            }
        }
        Ok(blk)
    }
}

/// Full serialized Zcash transaction returned by `GetTransaction` or sent to `SendTransaction`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RawTransaction {
    pub data: Vec<u8>,
    pub height: u64,
}

impl RawTransaction {
    pub fn encode_proto(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_bytes_field(&mut out, 1, &self.data);
        encode_varint_field(&mut out, 2, self.height);
        out
    }

    pub fn decode_proto(bytes: &[u8]) -> Result<Self, LightdError> {
        let mut cur = 0;
        let mut tx = Self::default();
        while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
            match (field, val) {
                (1, ProtoField::Bytes(b)) => tx.data = b.to_vec(),
                (2, ProtoField::Varint(v)) => tx.height = v,
                (1 | 2, _) => {
                    return Err(LightdError::ProtobufDecode(format!(
                        "unexpected wire type for RawTransaction field {field}"
                    )));
                }
                _ => {}
            }
        }
        Ok(tx)
    }
}

/// Broadcast result returned by `CompactTxStreamer/SendTransaction`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SendResponse {
    pub error_code: i32,
    pub error_message: String,
}

impl SendResponse {
    pub fn encode_proto(&self) -> Vec<u8> {
        let mut out = Vec::new();
        if self.error_code != 0 {
            // Protobuf int32 negative values sign-extend to 64-bit two's-complement varints.
            encode_varint_field(&mut out, 1, (self.error_code as i64) as u64);
        }
        encode_bytes_field(&mut out, 2, self.error_message.as_bytes());
        out
    }

    pub fn decode_proto(bytes: &[u8]) -> Result<Self, LightdError> {
        let mut cur = 0;
        let mut resp = Self::default();
        while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
            match (field, val) {
                (1, ProtoField::Varint(v)) => resp.error_code = v as i32,
                (2, ProtoField::Bytes(b)) => {
                    resp.error_message = decode_utf8(b, "SendResponse.error_message")?;
                }
                (1 | 2, _) => {
                    return Err(LightdError::ProtobufDecode(format!(
                        "unexpected wire type for SendResponse field {field}"
                    )));
                }
                _ => {}
            }
        }
        Ok(resp)
    }
}

fn decode_balance_proto(bytes: &[u8]) -> Result<u64, LightdError> {
    let mut cur = 0;
    let mut value_zat: i64 = 0;
    while let Some((field, val)) = next_proto_field(bytes, &mut cur)? {
        match (field, val) {
            (1, ProtoField::Varint(v)) => value_zat = v as i64,
            (1, _) => {
                return Err(LightdError::ProtobufDecode(
                    "unexpected wire type for Balance.valueZat".into(),
                ));
            }
            _ => {}
        }
    }
    if value_zat < 0 {
        return Err(LightdError::ProtobufDecode(format!(
            "negative Balance.valueZat ({value_zat})"
        )));
    }
    Ok(value_zat as u64)
}

// ============================================================================
// HTTP/2 & gRPC Trailer Parser
// ============================================================================

fn percent_decode_lossy(input: &str) -> String {
    let raw = input.as_bytes();
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'%'
            && i + 2 < raw.len()
            && let (Some(hi), Some(lo)) = (hex_nibble(raw[i + 1]), hex_nibble(raw[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(raw[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

const fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn check_http_and_grpc_headers(raw_headers: &str) -> Result<(), LightdError> {
    let mut last_http_status: Option<(u16, String)> = None;
    let mut grpc_status: Option<i32> = None;
    let mut grpc_message = String::new();

    for raw_line in raw_headers.lines() {
        let line = raw_line.trim();
        if line.starts_with("HTTP/") {
            let mut parts = line.splitn(3, char::is_whitespace);
            let _proto = parts.next();
            if let Some(code_str) = parts.next()
                && let Ok(code) = code_str.parse::<u16>()
            {
                let reason = parts.next().unwrap_or("").trim().to_owned();
                last_http_status = Some((code, reason));
            }
        } else if let Some((k, v)) = line.split_once(':') {
            let key = k.trim();
            let val = v.trim();
            if key.eq_ignore_ascii_case("grpc-status") {
                grpc_status = Some(val.parse::<i32>().map_err(|_| {
                    LightdError::InvalidGrpcFrame(format!("invalid grpc-status trailer `{val}`"))
                })?);
            } else if key.eq_ignore_ascii_case("grpc-message") {
                grpc_message = percent_decode_lossy(val);
            }
        }
    }

    if let Some((status, reason)) = last_http_status
        && status != 200
    {
        return Err(LightdError::HttpStatus {
            status,
            message: reason,
        });
    }
    if let Some(code) = grpc_status
        && code != 0
    {
        return Err(LightdError::GrpcStatus {
            code,
            message: grpc_message,
        });
    }
    Ok(())
}

// ============================================================================
// `LightwalletdClient` (`curl --http2` Unary gRPC Transport)
// ============================================================================

/// Zero-dependency Zcash `lightwalletd` unary gRPC client backed by `curl --http2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LightwalletdClient {
    pub endpoint: String,
}

impl Default for LightwalletdClient {
    fn default() -> Self {
        Self::testnet_default()
    }
}

impl LightwalletdClient {
    pub fn new(endpoint: impl Into<String>) -> Self {
        Self {
            endpoint: endpoint.into(),
        }
    }

    /// Client targeting the default live Zcash Testnet endpoint (`https://testnet.zec.rocks:443`).
    pub fn testnet_default() -> Self {
        Self::new(DEFAULT_TESTNET_LIGHTWALLETD_ENDPOINT)
    }

    /// Client reading `ZCASH_LIGHTWALLETD_URL` from process env (or workspace `.env`),
    /// falling back to `https://testnet.zec.rocks:443`.
    pub fn from_env_or_default() -> Self {
        let url = lookup_config_var("ZCASH_LIGHTWALLETD_URL")
            .unwrap_or_else(|| DEFAULT_TESTNET_LIGHTWALLETD_ENDPOINT.to_owned());
        Self::new(url)
    }

    fn raw_grpc_rpc(&self, method: &str, request_proto: &[u8]) -> Result<Vec<u8>, LightdError> {
        let request_frame = encode_grpc_frame(request_proto)?;
        let url = format!(
            "{}/cash.z.wallet.sdk.rpc.CompactTxStreamer/{}",
            self.endpoint.trim_end_matches('/'),
            method
        );

        let seq = HEADER_DUMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let hdr_path = std::env::temp_dir().join(format!(
            "fc_zcash_lightd_hdr_{}_{}.txt",
            std::process::id(),
            seq
        ));

        let mut child = Command::new("curl")
            .arg("--silent")
            .arg("--show-error")
            .arg("--max-time")
            .arg("30")
            .arg("--http2")
            .arg("-X")
            .arg("POST")
            .arg("-H")
            .arg("content-type: application/grpc")
            .arg("-H")
            .arg("te: trailers")
            .arg("-D")
            .arg(&hdr_path)
            .arg("--data-binary")
            .arg("@-")
            .arg(&url)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| LightdError::Transport(format!("failed to spawn curl: {e}")))?;

        if let Some(mut stdin) = child.stdin.take()
            && let Err(e) = stdin.write_all(&request_frame)
        {
            let _ = child.kill();
            let _ = child.wait();
            let _ = std::fs::remove_file(&hdr_path);
            return Err(LightdError::Transport(format!(
                "failed writing gRPC request frame to curl stdin: {e}"
            )));
        }

        let output = child.wait_with_output().map_err(|e| {
            let _ = std::fs::remove_file(&hdr_path);
            LightdError::Transport(format!("failed waiting for curl: {e}"))
        })?;

        let raw_headers = std::fs::read_to_string(&hdr_path).unwrap_or_default();
        let _ = std::fs::remove_file(&hdr_path);

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
            return Err(LightdError::Transport(format!(
                "curl failed ({}): {}",
                output.status, stderr
            )));
        }

        check_http_and_grpc_headers(&raw_headers)?;
        Ok(output.stdout)
    }

    fn unary_rpc(&self, method: &str, request_proto: &[u8]) -> Result<Vec<u8>, LightdError> {
        let raw = self.raw_grpc_rpc(method, request_proto)?;
        let resp_proto = decode_grpc_frame(&raw)?;
        Ok(resp_proto.to_vec())
    }

    fn server_streaming_rpc(
        &self,
        method: &str,
        request_proto: &[u8],
    ) -> Result<Vec<Vec<u8>>, LightdError> {
        let raw = self.raw_grpc_rpc(method, request_proto)?;
        let mut msgs = Vec::new();
        let mut pos = 0usize;
        while pos < raw.len() {
            if pos + 5 > raw.len() {
                return Err(LightdError::InvalidGrpcFrame(
                    "truncated streaming gRPC frame header".into(),
                ));
            }
            if raw[pos] != 0 {
                return Err(LightdError::InvalidGrpcFrame(format!(
                    "unsupported compressed streaming gRPC frame flag {}",
                    raw[pos]
                )));
            }
            let len = u32::from_be_bytes([raw[pos + 1], raw[pos + 2], raw[pos + 3], raw[pos + 4]])
                as usize;
            pos += 5;
            if pos + len > raw.len() {
                return Err(LightdError::InvalidGrpcFrame(
                    "truncated streaming gRPC frame payload".into(),
                ));
            }
            msgs.push(raw[pos..pos + len].to_vec());
            pos += len;
        }
        Ok(msgs)
    }

    /// `CompactTxStreamer/GetLightdInfo(Empty) -> LightdInfo`
    pub fn get_lightd_info(&self) -> Result<LightdInfo, LightdError> {
        let resp = self.unary_rpc("GetLightdInfo", &[])?;
        LightdInfo::decode_proto(&resp)
    }

    /// `CompactTxStreamer/GetLatestBlock(ChainSpec) -> BlockID`
    pub fn get_latest_block(&self) -> Result<BlockId, LightdError> {
        let resp = self.unary_rpc("GetLatestBlock", &[])?;
        BlockId::decode_proto(&resp)
    }

    /// `CompactTxStreamer/GetBlock(BlockID) -> CompactBlock`
    pub fn get_block(&self, height: u64) -> Result<CompactBlockSummary, LightdError> {
        let req = BlockId {
            height,
            hash: Vec::new(),
        }
        .encode_proto();
        let resp = self.unary_rpc("GetBlock", &req)?;
        CompactBlockSummary::decode_proto(&resp)
    }

    /// `CompactTxStreamer/GetBlockRange(BlockRange) -> stream CompactBlock`
    pub fn get_block_range(
        &self,
        start_height: u64,
        end_height: u64,
    ) -> Result<Vec<CompactBlockSummary>, LightdError> {
        if end_height < start_height {
            return Ok(Vec::new());
        }
        let start_b = BlockId {
            height: start_height,
            hash: Vec::new(),
        }
        .encode_proto();
        let end_b = BlockId {
            height: end_height,
            hash: Vec::new(),
        }
        .encode_proto();
        let mut req = Vec::new();
        encode_bytes_field(&mut req, 1, &start_b);
        encode_bytes_field(&mut req, 2, &end_b);
        let frames = self.server_streaming_rpc("GetBlockRange", &req)?;
        let mut blocks = Vec::with_capacity(frames.len());
        for frame in frames {
            blocks.push(CompactBlockSummary::decode_proto(&frame)?);
        }
        Ok(blocks)
    }

    /// `CompactTxStreamer/GetTaddressBalance(AddressList) -> Balance`
    pub fn get_taddress_balance(&self, address: &str) -> Result<u64, LightdError> {
        let mut req = Vec::new();
        encode_bytes_field(&mut req, 1, address.as_bytes());
        let resp = self.unary_rpc("GetTaddressBalance", &req)?;
        decode_balance_proto(&resp)
    }

    /// `CompactTxStreamer/GetTransaction(TxFilter) -> RawTransaction`
    ///
    /// Note: `txid_le` is the 32-byte internal little-endian transaction hash
    /// (matching `CompactTx.hash` in `CompactBlockSummary::tx_hashes`).
    pub fn get_transaction(&self, txid_le: &[u8; 32]) -> Result<RawTransaction, LightdError> {
        let mut req = Vec::new();
        // TxFilter.hash is field 3 (`bytes hash = 3;`).
        encode_bytes_field(&mut req, 3, txid_le);
        let resp = self.unary_rpc("GetTransaction", &req)?;
        RawTransaction::decode_proto(&resp)
    }

    /// `CompactTxStreamer/SendTransaction(RawTransaction) -> SendResponse`
    pub fn send_transaction(&self, raw_tx: &[u8]) -> Result<SendResponse, LightdError> {
        let req = RawTransaction {
            data: raw_tx.to_vec(),
            height: 0,
        }
        .encode_proto();
        let resp = self.unary_rpc("SendTransaction", &req)?;
        SendResponse::decode_proto(&resp)
    }

    /// Fetch the live `get_latest_block().height` from `lightwalletd` and advance
    /// `expiry_machine` against the real Zcash L1 tip, returning `(live_tip_height, expired_txids)`.
    pub fn check_expiry_against_live_tip(
        &self,
        expiry_machine: &mut ExpiryStateMachine,
    ) -> Result<(u64, Vec<Hash32>), LightdError> {
        let latest = self.get_latest_block()?;
        let tip_u32 = u32::try_from(latest.height)
            .map_err(|_| LightdError::HeightOverflow(latest.height))?;
        let expired = expiry_machine.advance_chain_height(tip_u32);
        Ok((latest.height, expired))
    }
}

/// Read a non-secret configuration variable from the process environment, falling back
/// to a workspace `.env` file if present.
pub(crate) fn lookup_config_var(key: &str) -> Option<String> {
    if let Ok(val) = std::env::var(key) {
        let trimmed = val.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_owned());
        }
    }
    let candidates = [
        std::path::PathBuf::from(".env"),
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../.env"),
    ];
    for path in candidates {
        if let Ok(contents) = std::fs::read_to_string(&path) {
            for raw_line in contents.lines() {
                let line = raw_line.trim();
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                if let Some((k, v)) = line.split_once('=')
                    && k.trim() == key
                {
                    let cleaned = v.trim().trim_matches('"').trim_matches('\'').trim();
                    if !cleaned.is_empty() {
                        return Some(cleaned.to_owned());
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Tests (Offline Unit Tests + Ignored Live Zcash Testnet Integration Test)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Nu8V7TxBuilder, TxStatus};
    use fc_boundary::{ZcashOutpoint, encode_hex, pure_hash};

    #[test]
    fn protobuf_varint_and_grpc_frame_roundtrip() {
        let boundary_values = [
            0u64,
            1,
            127,
            128,
            255,
            300,
            16_383,
            16_384,
            u32::MAX as u64,
            4_750_123,
            u64::MAX >> 1,
            u64::MAX,
        ];
        for v in boundary_values {
            let mut buf = Vec::new();
            encode_varint(&mut buf, v);
            let mut cur = 0;
            let decoded = decode_varint(&buf, &mut cur).expect("valid varint");
            assert_eq!(decoded, v);
            assert_eq!(cur, buf.len());
        }

        let payload = b"zcash-nu8-lightwalletd-grpc-frame-test";
        let framed = encode_grpc_frame(payload).expect("frame encode");
        assert_eq!(framed[0], 0x00);
        assert_eq!(&framed[1..5], &(payload.len() as u32).to_be_bytes());
        let unframed = decode_grpc_frame(&framed).expect("frame decode");
        assert_eq!(unframed, payload);

        // Empty proto3 default payload (5-byte `[0, 0, 0, 0, 0]` frame) must roundtrip cleanly
        let empty_frame = encode_grpc_frame(&[]).unwrap();
        assert_eq!(empty_frame, vec![0x00, 0x00, 0x00, 0x00, 0x00]);
        assert!(decode_grpc_frame(&empty_frame).unwrap().is_empty());
    }

    #[test]
    fn malformed_grpc_frame_and_header_rejection() {
        // Shorter than 5-byte header
        assert!(matches!(
            decode_grpc_frame(&[0x00, 0x00, 0x00, 0x01]),
            Err(LightdError::InvalidGrpcFrame(_))
        ));

        // Compressed flag != 0x00 rejected
        assert!(matches!(
            decode_grpc_frame(&[0x01, 0x00, 0x00, 0x00, 0x00]),
            Err(LightdError::InvalidGrpcFrame(_))
        ));

        // Truncated payload (declares 10 bytes, only 3 bytes present)
        assert!(matches!(
            decode_grpc_frame(&[0x00, 0x00, 0x00, 0x00, 0x0A, 1, 2, 3]),
            Err(LightdError::InvalidGrpcFrame(_))
        ));

        // Trailing extra byte past declared length
        assert!(matches!(
            decode_grpc_frame(&[0x00, 0x00, 0x00, 0x00, 0x01, 0xAA, 0xBB]),
            Err(LightdError::InvalidGrpcFrame(_))
        ));

        // Non-zero gRPC trailer status rejected with decoded message
        let err_trailers = "HTTP/2 200\r\ncontent-type: application/grpc\r\ngrpc-status: 5\r\ngrpc-message: transaction%20not%20found\r\n";
        assert_eq!(
            check_http_and_grpc_headers(err_trailers),
            Err(LightdError::GrpcStatus {
                code: 5,
                message: "transaction not found".into(),
            })
        );
    }

    #[test]
    fn lightd_info_decoding_with_unknown_fields() {
        let expected = LightdInfo {
            version: "v0.4.18".into(),
            vendor: "ECC LightWalletD".into(),
            taddr_support: true,
            chain_name: "test".into(),
            sapling_activation_height: 280_000,
            consensus_branch_id: "c8e71055".into(),
            block_height: 4_795_000,
            estimated_height: 4_795_000,
            zcashd_subversion: "/Zebra:2.1.0/".into(),
        };

        let mut wire = expected.encode_proto();
        // Append unknown/ignored LightdInfo fields (`gitCommit = 8`, fixed32 = 99, fixed64 = 100)
        encode_bytes_field(&mut wire, 8, b"deadbeef");
        encode_tag(&mut wire, 99, WIRE_FIXED32);
        wire.extend_from_slice(&0x1234_5678u32.to_le_bytes());
        encode_tag(&mut wire, 100, WIRE_FIXED64);
        wire.extend_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());

        let framed = encode_grpc_frame(&wire).unwrap();
        let decoded = LightdInfo::decode_proto(decode_grpc_frame(&framed).unwrap())
            .expect("LightdInfo decode");
        assert_eq!(decoded, expected);
    }

    #[test]
    fn block_id_compact_block_and_raw_tx_decoding() {
        let bid = BlockId {
            height: 4_795_123,
            hash: vec![0x42; 32],
        };
        let bid_wire = bid.encode_proto();
        let bid_decoded = BlockId::decode_proto(&bid_wire).expect("BlockId decode");
        assert_eq!(bid_decoded, bid);

        // Build synthetic CompactBlock with 2 CompactTx entries
        let tx_hash_0 = vec![0xAA; 32];
        let tx_hash_1 = vec![0xBB; 32];
        let mut compact_tx_0 = Vec::new();
        encode_varint_field(&mut compact_tx_0, 1, 0);
        encode_bytes_field(&mut compact_tx_0, 2, &tx_hash_0);
        let mut compact_tx_1 = Vec::new();
        encode_varint_field(&mut compact_tx_1, 1, 1);
        encode_bytes_field(&mut compact_tx_1, 2, &tx_hash_1);

        let mut blk_wire = Vec::new();
        encode_varint_field(&mut blk_wire, 1, 4); // protoVersion
        encode_varint_field(&mut blk_wire, 2, 4_795_123);
        encode_bytes_field(&mut blk_wire, 3, &[0x11; 32]);
        encode_bytes_field(&mut blk_wire, 4, &[0x22; 32]);
        encode_varint_field(&mut blk_wire, 5, 1_775_000_000);
        encode_bytes_field(&mut blk_wire, 7, &compact_tx_0);
        encode_bytes_field(&mut blk_wire, 7, &compact_tx_1);

        let summary = CompactBlockSummary::decode_proto(&blk_wire).expect("CompactBlock decode");
        assert_eq!(summary.height, 4_795_123);
        assert_eq!(summary.hash, vec![0x11; 32]);
        assert_eq!(summary.prev_hash, vec![0x22; 32]);
        assert_eq!(summary.time, 1_775_000_000);
        assert_eq!(summary.vtx_count, 2);
        assert_eq!(summary.tx_hashes, vec![tx_hash_0, tx_hash_1]);

        let raw_tx = RawTransaction {
            data: vec![0x04, 0x00, 0x00, 0x80, 0x85, 0x20, 0x2f, 0x89],
            height: 4_795_123,
        };
        assert_eq!(
            RawTransaction::decode_proto(&raw_tx.encode_proto()).unwrap(),
            raw_tx
        );

        // Zero balance in proto3 is an empty message
        assert_eq!(decode_balance_proto(&[]).unwrap(), 0);
        let mut bal_wire = Vec::new();
        encode_varint_field(&mut bal_wire, 1, 125_000_000);
        assert_eq!(decode_balance_proto(&bal_wire).unwrap(), 125_000_000);
    }

    #[test]
    fn send_response_positive_and_negative_error_code_decoding() {
        let ok_resp = SendResponse {
            error_code: 0,
            error_message: String::new(),
        };
        assert!(ok_resp.encode_proto().is_empty());
        assert_eq!(SendResponse::decode_proto(&[]).unwrap(), ok_resp);

        let reject_resp = SendResponse {
            error_code: -26,
            error_message: "16: tx-expiring-soon".into(),
        };
        let encoded = reject_resp.encode_proto();
        let decoded = SendResponse::decode_proto(&encoded).expect("SendResponse decode");
        assert_eq!(decoded, reject_resp);
    }

    #[test]
    #[ignore]
    fn live_testnet_zec_rocks_nu8_rpc_and_block_check() {
        let client = LightwalletdClient::from_env_or_default();
        println!("[live-zcash] Connecting to lightwalletd endpoint: {}", client.endpoint);

        // 1. GetLightdInfo
        let info = client
            .get_lightd_info()
            .expect("live GetLightdInfo RPC must succeed");
        println!(
            "[live-zcash] LightdInfo: version={} vendor={} chain_name={} height={} est_height={} branch_id={} subversion={} taddr_support={}",
            info.version,
            info.vendor,
            info.chain_name,
            info.block_height,
            info.estimated_height,
            info.consensus_branch_id,
            info.zcashd_subversion,
            info.taddr_support,
        );
        assert_eq!(info.chain_name, "test", "expected Zcash testnet chain_name");
        assert!(
            info.block_height > 4_700_000,
            "expected testnet block_height > 4_700_000, got {}",
            info.block_height
        );

        // 2. GetLatestBlock & GetBlock(latest.height)
        let latest = client
            .get_latest_block()
            .expect("live GetLatestBlock RPC must succeed");
        assert!(latest.height > 4_700_000);
        let tip_block = client
            .get_block(latest.height)
            .expect("live GetBlock(latest.height) RPC must succeed");
        assert_eq!(tip_block.height, latest.height);
        println!(
            "[live-zcash] Latest tip block: height={} hash_le={} time={} compact_vtx_count={}",
            tip_block.height,
            encode_hex(&tip_block.hash),
            tip_block.time,
            tip_block.vtx_count,
        );

        // 3. GetTaddressBalance
        let probe_taddr = lookup_config_var("ZCASH_TESTNET_TADDR")
            .unwrap_or_else(|| DEFAULT_TESTNET_PROBE_TADDR.to_owned());
        let balance_zat = client
            .get_taddress_balance(&probe_taddr)
            .expect("live GetTaddressBalance RPC must succeed");
        println!(
            "[live-zcash] Live t-addr balance for {}: {} zatoshis",
            probe_taddr, balance_zat
        );

        // 4. Advance ExpiryStateMachine against real live testnet tip
        let tip_u32 = u32::try_from(latest.height).expect("testnet height fits u32");
        let outpoint_expiring = ZcashOutpoint {
            txid: pure_hash(b"live-tip-expiring-carrier-0"),
            vout: 0,
        };
        let outpoint_active = ZcashOutpoint {
            txid: pure_hash(b"live-tip-active-carrier-1"),
            vout: 0,
        };
        let seed = pure_hash(b"live-tip-bonsai-seed");
        let dest = pure_hash(b"live-tip-bonsai-dest");

        let (tx_expiring, _) = Nu8V7TxBuilder::new(tip_u32 - 5)
            .add_bonsai_input(outpoint_expiring, 300_000, seed)
            .add_bonsai_carrier_output(195_000, dest)
            .add_opaque_opret(pure_hash(b"live-tip-opret-expiring"))
            .build_and_sign()
            .unwrap();
        let (tx_active, _) = Nu8V7TxBuilder::new(tip_u32 + 40)
            .add_bonsai_input(outpoint_active, 300_000, seed)
            .add_bonsai_carrier_output(195_000, dest)
            .add_opaque_opret(pure_hash(b"live-tip-opret-active"))
            .build_and_sign()
            .unwrap();

        let mut expiry_machine = ExpiryStateMachine::new(100);
        expiry_machine.register_quarantined_outpoint(outpoint_expiring);
        expiry_machine.register_quarantined_outpoint(outpoint_active);
        let expired_id = expiry_machine
            .submit_pending(tx_expiring, tip_u32 - 25)
            .unwrap();
        let active_id = expiry_machine
            .submit_pending(tx_active, tip_u32 - 2)
            .unwrap();

        let (observed_tip, newly_expired) = client
            .check_expiry_against_live_tip(&mut expiry_machine)
            .expect("check_expiry_against_live_tip must succeed");
        assert!(observed_tip >= latest.height);
        assert_eq!(newly_expired, vec![expired_id]);
        assert!(expiry_machine.is_available(&outpoint_expiring));
        assert!(expiry_machine.is_locked_pending(&outpoint_active));
        assert!(matches!(
            expiry_machine.tx_status(&active_id),
            Some(TxStatus::Pending { .. })
        ));
        println!(
            "[live-zcash] check_expiry_against_live_tip verified at tip {}: expired 1 stale pending tx & kept 1 active pending tx locked",
            observed_tip
        );

        // 5. Stream the latest 6 compact blocks via GetBlockRange and fetch a real live testnet tx.
        let range_start = latest.height.saturating_sub(5);
        let streamed_blocks = client
            .get_block_range(range_start, latest.height)
            .expect("live GetBlockRange must succeed");
        assert_eq!(
            streamed_blocks.len(),
            (latest.height - range_start + 1) as usize
        );
        let total_orchard: usize = streamed_blocks.iter().map(|b| b.orchard_action_count).sum();
        let total_sapling: usize = streamed_blocks.iter().map(|b| b.sapling_output_count).sum();
        println!(
            "[live-zcash] GetBlockRange {}..={}: {} blocks, orchard_actions={}, sapling_outputs={}",
            range_start,
            latest.height,
            streamed_blocks.len(),
            total_orchard,
            total_sapling,
        );

        let mut candidate_tx: Option<(u64, [u8; 32])> = None;
        for blk in streamed_blocks.iter().rev() {
            if let Some(first_hash) = blk.tx_hashes.iter().find(|th| th.len() == 32) {
                let mut txid_le = [0u8; 32];
                txid_le.copy_from_slice(first_hash);
                candidate_tx = Some((blk.height, txid_le));
                break;
            }
        }
        let scan_floor = range_start;

        if let Some((blk_h, txid_le)) = candidate_tx {
            let raw_tx = client
                .get_transaction(&txid_le)
                .expect("live GetTransaction RPC must succeed");
            assert!(
                !raw_tx.data.is_empty(),
                "GetTransaction returned empty raw Zcash tx bytes"
            );
            let mut txid_display = txid_le;
            txid_display.reverse();
            println!(
                "[live-zcash] Fetched real live testnet tx from block {}: txid={} raw_bytes={} reported_height={}",
                blk_h,
                encode_hex(&txid_display),
                raw_tx.data.len(),
                raw_tx.height,
            );
        } else {
            println!(
                "[live-zcash] No shielded compact vtx found in blocks {}..={}; skipping GetTransaction probe",
                scan_floor, latest.height
            );
        }
    }
}
