use std::time::Instant;

use p3_field::PrimeField32;
use p3_recursion::artifact::{
    ArtifactLimits, CanonicalStatement, ExpectedVerifierArtifact, PortableArtifactExport,
    PortableArtifactImport, TypedArtifactVerifier, VerifiedArtifactProof,
};

use crate::in_circuit_recursion::{
    make_fri_stark_config, FriStarkConfig, FriVal, RecursionFriPolicy,
};

use super::{prepared::POLICY, Certified, Note, WIDTH};

const NOTE_TAG: &[u8; 4] = b"FCN1";
const MAX_WIRE_BYTES: usize = 2 * 1024 * 1024;

pub(super) fn encode_note(note: &Certified<Note>) -> Result<Vec<u8>, String> {
    encode_continuation(NOTE_TAG, &note.claim, &note.proof_bytes)
}

pub(super) fn encode_continuation(
    tag: &[u8; 4],
    statement: &[FriVal],
    proof: &[u8],
) -> Result<Vec<u8>, String> {
    let mut data = Vec::new();
    data.extend(tag);
    for word in statement {
        data.extend(word.as_canonical_u32().to_le_bytes());
    }
    data.extend(proof);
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
    use p3_field::PrimeCharacteristicRing;
    open_continuation(
        NOTE_TAG,
        trusted_verifier,
        bytes,
        &expected.map(FriVal::from_u32),
    )
}

pub(super) fn open_continuation(
    tag: &[u8; 4],
    trusted_verifier: &[u8],
    bytes: &[u8],
    expected: &[FriVal],
) -> Result<
    (
        TypedArtifactVerifier<FriStarkConfig>,
        VerifiedArtifactProof<FriStarkConfig>,
    ),
    String,
> {
    let header_len = tag.len() + expected.len() * size_of::<u32>();
    if bytes.len() <= header_len || bytes.len() > MAX_WIRE_BYTES || !bytes.starts_with(tag) {
        return Err("unrecognized FRI continuation envelope".into());
    }
    let canonical: Vec<u8> = expected
        .iter()
        .flat_map(|word| word.as_canonical_u32().to_le_bytes())
        .collect();
    if bytes[tag.len()..header_len] != canonical {
        return Err("unexpected FRI continuation claim".into());
    }
    let authority = decode_verifier(trusted_verifier, POLICY)?;
    if authority.schema().base_len() != expected.len() {
        return Err("verifier is outside the continuation profile".into());
    }
    let verified = authority
        .import_proof(
            &bytes[header_len..],
            CanonicalStatement::new(&canonical, expected.len()),
        )
        .map_err(|e| format!("verify serialized continuation: {e:?}"))?;
    Ok((authority, verified))
}

pub(super) fn decode_verifier(
    bytes: &[u8],
    policy: RecursionFriPolicy,
) -> Result<TypedArtifactVerifier<FriStarkConfig>, String> {
    TypedArtifactVerifier::decode_with_config(
        make_fri_stark_config(policy),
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
