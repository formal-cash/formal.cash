use std::time::Instant;

use p3_field::PrimeField32;
use p3_recursion::artifact::{
    ArtifactLimits, CanonicalStatement, ExpectedVerifierArtifact, PortableArtifactExport,
    PortableArtifactImport, TypedArtifactVerifier, VerifiedArtifactProof,
};

use crate::in_circuit_recursion::{make_fri_stark_config, FriStarkConfig};

use super::{prepared::POLICY, Certified, Note, WIDTH};

const NOTE_TAG: &[u8; 4] = b"FCN1";
const CLAIM_BYTES: usize = WIDTH * size_of::<u32>();
const HEADER_BYTES: usize = NOTE_TAG.len() + CLAIM_BYTES;
const MAX_WIRE_BYTES: usize = 2 * 1024 * 1024;

pub(super) fn encode_note(note: &Certified<Note>) -> Result<Vec<u8>, String> {
    let mut data = Vec::with_capacity(HEADER_BYTES + note.proof_bytes.len());
    data.extend(NOTE_TAG);
    for word in &note.claim {
        data.extend(word.as_canonical_u32().to_le_bytes());
    }
    data.extend(&note.proof_bytes);
    if data.len() > MAX_WIRE_BYTES {
        return Err(format!("note exceeds {MAX_WIRE_BYTES} bytes"));
    }
    Ok(data)
}

pub(super) fn open_note(
    trusted_verifier: &[u8],
    bytes: &[u8],
    expected: [u32; WIDTH],
) -> Result<
    (
        TypedArtifactVerifier<FriStarkConfig>,
        VerifiedArtifactProof<FriStarkConfig>,
    ),
    String,
> {
    if bytes.len() <= HEADER_BYTES || bytes.len() > MAX_WIRE_BYTES || !bytes.starts_with(NOTE_TAG) {
        return Err("unrecognized counter note envelope".into());
    }
    let expected = expected.map(u32::to_le_bytes).concat();
    if bytes[NOTE_TAG.len()..HEADER_BYTES] != expected {
        return Err("unexpected counter note claim".into());
    }
    let authority = decode_verifier(trusted_verifier)?;
    if authority.schema().base_len() != WIDTH {
        return Err("verifier is outside the counter note profile".into());
    }
    let verified = authority
        .import_proof(
            &bytes[HEADER_BYTES..],
            CanonicalStatement::new(&expected, WIDTH),
        )
        .map_err(|e| format!("verify serialized counter note: {e:?}"))?;
    Ok((authority, verified))
}

pub(super) fn decode_verifier(
    bytes: &[u8],
) -> Result<TypedArtifactVerifier<FriStarkConfig>, String> {
    TypedArtifactVerifier::decode_with_config(
        make_fri_stark_config(POLICY),
        bytes,
        ExpectedVerifierArtifact::from_trusted_bytes(bytes),
        ArtifactLimits::default(),
    )
    .map_err(|e| format!("import locally provisioned FRI verifier: {e:?}"))
}

pub(super) fn export<K>(value: &mut Certified<K>) -> Result<(), String> {
    let start = Instant::now();
    let limits = ArtifactLimits::default();
    value.verifier_bytes = value
        .verifier
        .encode_verifier_artifact(limits)
        .map_err(|e| format!("export FRI verifier: {e:?}"))?;
    value.proof_bytes = value
        .verifier
        .encode_proof_artifact(&value.proof, limits)
        .map_err(|e| format!("export FRI proof: {e:?}"))?;
    value.encode_time = start.elapsed();
    Ok(())
}
