//! Circuit-native PCD v1 mint, payment and branch transitions.

use std::{fs, path::Path, time::Instant};

use fc_air::pcd_v1::{addition_carries, AMOUNT_BYTES, RADIX};
use fc_boundary::pcd::NoteClaim;
use fc_boundary::{unpack_koala_root, Hash32, DOMAIN_NOTE, DOMAIN_SEAL};
use p3_circuit::{ExprId, StatementExport};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_recursion::TrustedPreparedInput;

use crate::in_circuit_recursion::{FriChallenge, FriVal, RecursionFriPolicy};
use crate::pcd::application::{Action, Delivery, Genesis};
use crate::pcd::fixtures::{self, Event, CHECKPOINT};
use crate::pcd::settlement::{hash_bytes, HASH_EVENT_ID, HASH_MONETARY, HASH_TRANSITION};

use super::{
    compose,
    path_budget::{BudgetCircuit, Digest, ExternalIdPacking},
    prepared, wire, Certified,
};

pub(super) const CLAIM_WORDS: usize = NoteClaim::LEN / 2;
const NOTE_TAG: &[u8; 4] = b"FCM3";
// Dedicated domain for the canonical NoteClaim used by the digest statement.
const HASH_NOTE_CLAIM: u32 = 13;

#[derive(Clone, Copy)]
pub enum ClaimStatement {
    Full,
    Digest,
}

impl ClaimStatement {
    pub(super) fn width(self) -> usize {
        match self {
            Self::Full => CLAIM_WORDS,
            Self::Digest => 8,
        }
    }

    pub(super) fn words(self, claim: &NoteClaim) -> Result<Vec<FriVal>, String> {
        match self {
            Self::Full => claim_words(claim),
            Self::Digest => {
                let bytes = claim
                    .encode()
                    .map_err(|e| format!("encode monetary claim: {e:?}"))?;
                Ok(hash_bytes(HASH_NOTE_CLAIM, &bytes)
                    .limbs
                    .map(FriVal::from_u32)
                    .to_vec())
            }
        }
    }

    fn tag(self) -> &'static [u8; 4] {
        match self {
            Self::Full => b"FCF4",
            Self::Digest => b"FCD1",
        }
    }
}

#[derive(Clone, Copy)]
pub struct ColdProfile {
    pub statement: ClaimStatement,
    pub ids: ExternalIdPacking,
    pub fri: RecursionFriPolicy,
}

impl From<ClaimStatement> for ColdProfile {
    fn from(statement: ClaimStatement) -> Self {
        Self {
            statement,
            ids: ExternalIdPacking::default(),
            fri: prepared::POLICY,
        }
    }
}

pub(super) enum MonetaryNote {}
pub(super) enum MonetaryStep {}
pub(super) enum MonetarySplitStep {}
pub(super) enum MonetaryPair {}

const OUTPUT_ID: std::ops::Range<usize> = 71..104;
const COMMITMENT: std::ops::Range<usize> = 104..136;
const HEIGHT: std::ops::Range<usize> = 168..172;

struct NoteTargets {
    amount: Vec<ExprId>,
    commitment: Digest,
    outpoint: Vec<ExprId>,
}

impl BudgetCircuit {
    fn note(&mut self, delivery: &Delivery, asset: &[ExprId]) -> Result<NoteTargets, String> {
        let mut outpoint = self.external_id(&delivery.opening.outpoint.txid)?;
        outpoint.extend(self.bytes(&delivery.opening.outpoint.vout.to_le_bytes())?);
        let blinding = self.bytes(&delivery.opening.blinding)?;
        let mut seal = self.constants(&[DOMAIN_SEAL]);
        seal.extend_from_slice(&outpoint);
        seal.extend(self.constants(&[1])); // PQ carrier kind.
        seal.extend(blinding);
        let digest = self.hash_bytes(HASH_MONETARY, &seal)?;
        let owner = self.digest_bytes(digest)?;

        let amount = self.nonzero_amount(delivery.note.amount)?;
        let nonce = self.bytes(&delivery.note.nonce)?;
        let mut note = self.constants(&[DOMAIN_NOTE]);
        note.extend_from_slice(asset);
        note.extend_from_slice(&amount);
        note.extend(owner);
        // BonsaiCarrier and an unconditional policy. The policy payload consists
        // of the empty authorization payload's u32 length and the policy tag.
        note.extend(self.constants(&[1, 5, 0, 0, 0, 0, 0, 0, 0, 0]));
        note.extend(nonce);
        let commitment = self.hash_bytes(HASH_MONETARY, &note)?;
        Ok(NoteTargets {
            amount,
            commitment,
            outpoint,
        })
    }

    pub(super) fn nonzero_amount(&mut self, value: u64) -> Result<Vec<ExprId>, String> {
        let amount = self.bytes(&value.to_le_bytes())?;
        let sum = amount
            .iter()
            .copied()
            .fold(ExprId::ZERO, |acc, byte| self.builder.add(acc, byte));
        let native_sum = value
            .to_le_bytes()
            .iter()
            .copied()
            .map(u32::from)
            .sum::<u32>();
        self.nonzero(sum, FriChallenge::from_u32(native_sum));
        Ok(amount)
    }

    pub(super) fn nonzero(&mut self, target: ExprId, value: FriChallenge) {
        let inverse = self.input(value.try_inverse().unwrap_or(FriChallenge::ZERO));
        let product = self.builder.mul(target, inverse);
        let one = self.constant(1);
        self.equal(&[product], &[one]);
    }

    fn distinct(
        &mut self,
        left: &[ExprId],
        right: &[ExprId],
        native_left: &[u8],
        native_right: &[u8],
    ) {
        let index = native_left
            .iter()
            .zip(native_right)
            .position(|(l, r)| l != r)
            .unwrap_or(0);
        // The selected coordinate is part of this verifier's relation. This is a
        // witness of inequality, with the index fixed during fixture preparation.
        let delta = self.builder.sub(left[index], right[index]);
        self.nonzero(
            delta,
            FriChallenge::from_u8(native_left[index]) - FriChallenge::from_u8(native_right[index]),
        );
    }

    pub(super) fn sum_amounts(
        &mut self,
        left: &[ExprId],
        right: &[ExprId],
        result: &[ExprId],
        left_value: u64,
        right_value: u64,
    ) -> Result<(), String> {
        let carries = addition_carries(left_value.to_le_bytes(), right_value.to_le_bytes())
            .ok_or("monetary addition overflows u64")?;
        let radix = self.constant(RADIX);
        let mut carry_in = ExprId::ZERO;
        for (i, &carry) in carries.iter().enumerate().take(AMOUNT_BYTES) {
            let carry_out = if i + 1 == AMOUNT_BYTES {
                ExprId::ZERO
            } else {
                let bit = self.input(FriChallenge::from_u8(u8::from(carry)));
                self.builder.assert_bool(bit);
                bit
            };
            let sum = self.builder.add(left[i], right[i]);
            let sum = self.builder.add(sum, carry_in);
            let expected = self.builder.mul_add(radix, carry_out, result[i]);
            self.equal(&[sum], &[expected]);
            carry_in = carry_out;
        }
        Ok(())
    }

    fn export_claim(
        &mut self,
        bytes: &[ExprId],
        expected: &NoteClaim,
        statement: ClaimStatement,
    ) -> Result<(), String> {
        match statement {
            ClaimStatement::Full => {
                let radix = self.constant(RADIX);
                let words = bytes
                    .chunks_exact(2)
                    .map(|chunk| self.builder.mul_add(chunk[1], radix, chunk[0]));
                self.exports.extend(words.map(StatementExport::Base));
            }
            ClaimStatement::Digest => {
                let digest = self.hash_bytes(HASH_NOTE_CLAIM, bytes)?;
                self.exports.extend(digest.map(StatementExport::Extension));
            }
        }
        self.statement.extend(statement.words(expected)?);
        Ok(())
    }
}

fn outpoint_bytes(value: fc_boundary::ZcashOutpoint) -> Vec<u8> {
    let mut bytes = value.txid.to_vec();
    bytes.extend(value.vout.to_le_bytes());
    bytes
}

pub(super) fn claim_words(claim: &NoteClaim) -> Result<Vec<FriVal>, String> {
    let bytes = claim
        .encode()
        .map_err(|e| format!("encode monetary claim: {e:?}"))?;
    Ok(bytes
        .chunks_exact(2)
        .map(|chunk| FriVal::from_u16(u16::from_le_bytes([chunk[0], chunk[1]])))
        .collect())
}

fn build_relation(
    genesis: &Genesis,
    event: &Event,
    selected: &[usize],
    statement: ClaimStatement,
    ids: ExternalIdPacking,
) -> Result<BudgetCircuit, String> {
    let (num_inputs, num_outputs) = event.action.arity();
    if event.parents.len() != num_inputs
        || event.inputs.len() != num_inputs
        || event.outputs.len() != num_outputs
        || event.projected.claims.len() != num_outputs
        || event.spent.len() != num_inputs.max(1)
        || selected.is_empty()
        || selected.iter().any(|&slot| slot >= num_outputs)
    {
        return Err("monetary witness arity".into());
    }
    let mut circuit = BudgetCircuit::with_id_packing(ids);
    let paths = circuit.authenticate(event)?;
    let fact = paths.fact;
    if paths.parent_entries.len() != num_inputs {
        return Err("monetary settlement parent arity".into());
    }
    let context = genesis.context;
    let network = circuit.constants(&[context.network as u8]);
    circuit.equal(&fact[4..5], &network);
    let genesis_id = circuit.constants(&context.genesis);
    let asset = circuit.constants(&context.asset);
    let mut claim_context = circuit.constants(b"FCQ1");
    claim_context.extend(circuit.constants(&fc_boundary::pcd::RULESET.to_le_bytes()));
    claim_context.extend_from_slice(&network);
    claim_context.extend_from_slice(&genesis_id);
    claim_context.extend_from_slice(&asset);

    if event.body_height < CHECKPOINT.height || event.body_height > event.tip.height {
        return Err("body height outside the canonical fixture window".into());
    }
    let mut parent_claims = Vec::with_capacity(num_inputs);
    let mut input_notes = Vec::with_capacity(num_inputs);
    for ((parent, delivery), block) in event
        .parents
        .iter()
        .zip(&event.inputs)
        .zip(&paths.parent_entries)
    {
        if parent.height >= event.tip.height || parent.height > event.body_height {
            return Err("parent height outside the canonical fixture window".into());
        }
        let encoded = parent.encode().map_err(|e| format!("{e:?}"))?;
        // The authenticated entry is exactly the block after the parent's claim.
        let next_height = parent
            .height
            .checked_add(1)
            .ok_or("parent height overflow")?;
        circuit.equal_bytes(&block.bytes[37..41], &next_height.to_le_bytes());
        let note = circuit.note(delivery, &asset)?;
        // Reuse the derived commitment and authenticated prefix in the claim.
        // The exported claim binds these values to the verified parent.
        let event_id = circuit.encoded_field_digest(&parent.output.event_id)?;
        let mut claim = claim_context.clone();
        claim.extend(circuit.digest_bytes(event_id)?);
        claim.extend(circuit.bytes(&encoded[103..104])?);
        claim.extend(circuit.digest_bytes(note.commitment)?);
        claim.extend_from_slice(&block.bytes[41..73]);
        claim.extend(circuit.constants(&encoded[HEIGHT]));
        claim.extend(circuit.bytes(&encoded[172..])?);
        parent_claims.push(claim);
        input_notes.push(note);
    }
    let output_notes = event
        .outputs
        .iter()
        .map(|output| circuit.note(output, &asset))
        .collect::<Result<Vec<_>, _>>()?;

    let spent = if event.action == Action::Mint {
        if num_inputs != 0 || event.tip.height != CHECKPOINT.height + 1 {
            return Err("mint must use the registered checkpoint seed".into());
        }
        circuit.equal_bytes(&output_notes[0].amount, &genesis.cap.to_le_bytes());
        let initial =
            unpack_koala_root(&genesis.initial_note).ok_or("noncanonical mint commitment")?;
        let initial = circuit.constant_digest(initial)?;
        circuit.equal(&output_notes[0].commitment, &initial);
        vec![circuit.constants(&outpoint_bytes(genesis.authority.outpoint))]
    } else {
        input_notes
            .iter()
            .map(|note| note.outpoint.clone())
            .collect::<Vec<_>>()
    };
    circuit.equal_bytes(&fact[109..110], &[spent.len() as u8]);
    let slots = &event.projected.wire_slots;
    if slots.len() != spent.len()
        || (spent.len() == 1 && slots != &[0])
        || (spent.len() == 2 && slots != &[0, 1] && slots != &[1, 0])
    {
        return Err("invalid carrier-slot mapping".into());
    }
    for (outpoint, &slot) in spent.iter().zip(slots) {
        let start = 110 + 37 * usize::from(slot);
        circuit.equal_external_id(&fact[start..start + 32], &outpoint[..32]);
        circuit.equal(&fact[start + 32..start + 36], &outpoint[32..]);
        circuit.equal_bytes(&fact[start + 36..start + 37], &[1]);
    }
    if spent.len() == 1 {
        circuit.equal_bytes(&fact[147..], &[0; 37]);
    } else {
        circuit.distinct(
            &spent[0],
            &spent[1],
            &outpoint_bytes(event.spent[0]),
            &outpoint_bytes(event.spent[1]),
        );
        let input_ids: Vec<Hash32> = event
            .parents
            .iter()
            .map(|parent| parent.output.event_id)
            .collect();
        let mut left = input_ids[0].to_vec();
        left.push(event.parents[0].output.output_index);
        let mut right = input_ids[1].to_vec();
        right.push(event.parents[1].output.output_index);
        // Canonical order is fixed by the selected distinguishing prefix of the
        // two IDs, rather than by their unequal branch depths.
        let i = left
            .iter()
            .zip(&right)
            .position(|(l, r)| l != r)
            .ok_or("duplicate parent ID")?;
        if left[i] >= right[i] {
            return Err("merge parents must be in canonical output-ID order".into());
        }
        circuit.equal(&parent_claims[0][71..71 + i], &parent_claims[1][71..71 + i]);
        circuit.equal_bytes(&parent_claims[0][71 + i..72 + i], &left[i..i + 1]);
        circuit.equal_bytes(&parent_claims[1][71 + i..72 + i], &right[i..i + 1]);
    }
    for (position, output) in output_notes.iter().enumerate() {
        let outpoint = outpoint_bytes(event.outputs[position].opening.outpoint);
        for (input, input_point) in spent.iter().zip(&event.spent) {
            circuit.distinct(
                &output.outpoint,
                input,
                &outpoint,
                &outpoint_bytes(*input_point),
            );
        }
        for (previous, previous_delivery) in output_notes[..position].iter().zip(&event.outputs) {
            circuit.distinct(
                &output.outpoint,
                &previous.outpoint,
                &outpoint,
                &outpoint_bytes(previous_delivery.opening.outpoint),
            );
        }
    }
    match event.action {
        Action::Mint => (),
        Action::Pay => circuit.equal(&input_notes[0].amount, &output_notes[0].amount),
        Action::Split => circuit.sum_amounts(
            &output_notes[0].amount,
            &output_notes[1].amount,
            &input_notes[0].amount,
            event.outputs[0].note.amount,
            event.outputs[1].note.amount,
        )?,
        Action::Merge => circuit.sum_amounts(
            &input_notes[0].amount,
            &input_notes[1].amount,
            &output_notes[0].amount,
            event.inputs[0].note.amount,
            event.inputs[1].note.amount,
        )?,
    }

    let mut body = circuit.constants(b"FCT1");
    body.extend_from_slice(&network);
    body.extend(circuit.constants(&[event.action as u8]));
    body.extend_from_slice(&genesis_id);
    body.extend_from_slice(&asset);
    body.extend(circuit.constants(&event.body_height.to_le_bytes()));
    body.extend(circuit.constants(&[num_inputs as u8, num_outputs as u8]));
    for parent in &parent_claims {
        body.extend_from_slice(&parent[OUTPUT_ID]);
        body.extend_from_slice(&parent[COMMITMENT]);
    }
    body.extend(spent.into_iter().flatten());
    let output_commitments = output_notes
        .iter()
        .map(|note| circuit.digest_bytes(note.commitment))
        .collect::<Result<Vec<_>, _>>()?;
    for commitment in &output_commitments {
        body.extend_from_slice(commitment);
    }
    body.extend(circuit.constants(&[0; 8]));
    let digest = circuit.hash_bytes(HASH_TRANSITION, &body)?;
    let digest = circuit.digest_bytes(digest)?;
    circuit.asset_map(paths.anchor, &asset, &digest)?;

    let mut event_id = network;
    event_id.extend(genesis_id);
    event_id.extend(asset);
    event_id.extend_from_slice(&fact[45..77]);
    event_id.extend(digest);
    let event_id = circuit.hash_bytes(HASH_EVENT_ID, &event_id)?;
    let output_prefix = circuit.digest_bytes(paths.current_root)?;

    for (targets, parent) in parent_claims.iter().zip(&event.parents) {
        circuit.export_claim(targets, parent, statement)?;
    }
    let event_id = circuit.digest_bytes(event_id)?;
    let rank =
        u16::try_from(event.projected.settlement.event.index).map_err(|_| "event rank overflow")?;
    for &slot in selected {
        let mut successor = claim_context.clone();
        successor.extend_from_slice(&event_id);
        successor.extend(circuit.constants(&[slot as u8]));
        successor.extend_from_slice(&output_commitments[slot]);
        successor.extend_from_slice(&output_prefix);
        successor.extend_from_slice(&fact[37..45]);
        successor.extend(circuit.constants(&rank.to_le_bytes()));
        circuit.export_claim(&successor, &event.projected.claims[slot], statement)?;
    }
    Ok(circuit)
}

fn prove<K>(genesis: &Genesis, event: &Event, selected: usize) -> Result<Certified<K>, String> {
    prove_with_statement(genesis, event, selected, ClaimStatement::Full)
}

fn prove_with_statement<K>(
    genesis: &Genesis,
    event: &Event,
    selected: usize,
    encoding: ClaimStatement,
) -> Result<Certified<K>, String> {
    prove_with_profile(genesis, event, selected, encoding.into())
}

fn prove_with_profile<K>(
    genesis: &Genesis,
    event: &Event,
    selected: usize,
    profile: ColdProfile,
) -> Result<Certified<K>, String> {
    prove_outputs(genesis, event, &[selected], profile)
}

fn prove_split(
    genesis: &Genesis,
    event: &Event,
    profile: ColdProfile,
) -> Result<Certified<MonetarySplitStep>, String> {
    if event.action != Action::Split {
        return Err("expected a Split event".into());
    }
    prove_outputs(genesis, event, &[0, 1], profile)
}

fn prove_outputs<K>(
    genesis: &Genesis,
    event: &Event,
    selected: &[usize],
    profile: ColdProfile,
) -> Result<Certified<K>, String> {
    let start = Instant::now();
    let BudgetCircuit {
        builder,
        witness,
        exports,
        statement,
        ..
    } = build_relation(genesis, event, selected, profile.statement, profile.ids)?;
    let prepared = prepared::prepare_exports_with_policy(builder, &exports, true, profile.fri)?;
    drop(exports);
    let preparation = start.elapsed();
    let mut runner = prepared.circuit.runner();
    runner
        .set_private_inputs(&witness)
        .map_err(|e| e.to_string())?;
    drop(witness);
    let start = Instant::now();
    let traces = runner
        .run()
        .map_err(|e| format!("monetary relation: {e}"))?;
    drop(prepared.circuit);
    let proof = prepared::prove(&prepared.prover, &traces)?;
    drop(traces);
    let verifier = prepared.prover.verifier();
    drop(prepared.prover);
    Certified::checked(proof, verifier, statement, preparation, start.elapsed())
}

fn import(
    note: &Certified<MonetaryNote>,
    expected: &NoteClaim,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    let expected = claim_words(expected)?;
    if note.claim != expected {
        return Err("accepted claim differs from the independent fixture projection".into());
    }
    let package = wire::encode_continuation(NOTE_TAG, &note.claim, &note.proof_bytes)?;
    wire::open_continuation(NOTE_TAG, &note.verifier_bytes, &package, &expected)
}

/// Serialized continuation and the locally constructed verifier for the fixture.
pub struct FixtureProof {
    pub proof: Vec<u8>,
    pub verifier: Vec<u8>,
}

impl From<Certified<MonetaryNote>> for FixtureProof {
    fn from(note: Certified<MonetaryNote>) -> Self {
        Self {
            proof: note.proof_bytes,
            verifier: note.verifier_bytes,
        }
    }
}

fn open_fixture_proof(
    verifier: &[u8],
    proof: &[u8],
    claim: &NoteClaim,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    open_proof_words(verifier, proof, &claim_words(claim)?, prepared::POLICY)
}

fn open_proof_words(
    verifier: &[u8],
    proof: &[u8],
    words: &[FriVal],
    policy: RecursionFriPolicy,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    use p3_field::PrimeField32;
    use p3_recursion::artifact::{CanonicalStatement, PortableArtifactImport};

    let authority = wire::decode_verifier(verifier, policy)?;
    let bytes: Vec<_> = words
        .iter()
        .flat_map(|word| word.as_canonical_u32().to_le_bytes())
        .collect();
    let verified = authority
        .import_proof(proof, CanonicalStatement::new(&bytes, words.len()))
        .map_err(|err| format!("verify fixture continuation: {err:?}"))?;
    Ok((authority, verified))
}

/// Verify against a verifier supplied by the local fixture profile.
pub fn verify_fixture_proof(
    verifier: &[u8],
    proof: &[u8],
    claim: &NoteClaim,
) -> Result<(), String> {
    let (authority, verified) = open_fixture_proof(verifier, proof, claim)?;
    if let Some(directory) = std::env::var_os("FC_PCD_FRI_QUERY_EXPORT") {
        let TrustedPreparedInput::BatchStark {
            proof: decoded,
            statement,
        } = verified.as_input()
        else {
            return Err("expected verified FRI batch for query audit".into());
        };
        super::opening_export::capture_outer_queries(
            std::path::Path::new(&directory),
            proof,
            authority.verifier(),
            decoded,
            statement,
        )?;
    }
    Ok(())
}

/// Compare the authenticated main trace commitments of an archived proof
/// and a recompiled proof for the same trusted verifier and claim.
pub fn audit_fixture_trace_commitment(
    verifier: &[u8],
    archived: &[u8],
    recompiled: &[u8],
    claim: &NoteClaim,
) -> Result<String, String> {
    let (_, archived) = open_fixture_proof(verifier, archived, claim)?;
    let (_, recompiled) = open_fixture_proof(verifier, recompiled, claim)?;
    let (
        TrustedPreparedInput::BatchStark {
            proof: archived, ..
        },
        TrustedPreparedInput::BatchStark {
            proof: recompiled, ..
        },
    ) = (archived.as_input(), recompiled.as_input())
    else {
        return Err("expected verified FRI batches for trace audit".into());
    };
    let cap = &archived.proof.commitments.main;
    if cap != &recompiled.proof.commitments.main {
        return Err("accepted archived main trace differs from the regenerated trace".into());
    }
    let bytes = postcard::to_allocvec(cap).map_err(|err| err.to_string())?;
    Ok(super::constraint_export::audit_id(&bytes))
}

/// Prove a wallet fixture Split once and return its two spendable projections.
pub fn prove_fixture_split(
    genesis: &Genesis,
    event: &Event,
    (verifier, proof): (&[u8], &[u8]),
) -> Result<[FixtureProof; 2], String> {
    let [claim] = event.parents.as_slice() else {
        return Err("Split requires exactly one parent".into());
    };
    let (authority, verified) = open_fixture_proof(verifier, proof, claim)?;
    let input = imported_input(&authority, &verified)?;
    let mode = ClaimStatement::Full;
    let step = prove_split(genesis, event, mode.into())?;
    Ok([
        compose::monetary_split_projection(input, &step, mode, 0)?.into(),
        compose::monetary_split_projection(input, &step, mode, 1)?.into(),
    ])
}

/// Prove an ordered two-input wallet Merge and return an ordinary continuation.
pub fn prove_fixture_merge(
    genesis: &Genesis,
    event: &Event,
    parents: [(&[u8], &[u8]); 2],
) -> Result<FixtureProof, String> {
    let [left_claim, right_claim] = event.parents.as_slice() else {
        return Err("Merge requires exactly two parents".into());
    };
    if event.action != Action::Merge {
        return Err("expected a Merge event".into());
    }
    let (left, left_proof) = open_fixture_proof(parents[0].0, parents[0].1, left_claim)?;
    let (right, right_proof) = open_fixture_proof(parents[1].0, parents[1].1, right_claim)?;
    let mode = ClaimStatement::Full;
    let pair = compose::monetary_pair(
        imported_input(&left, &left_proof)?,
        imported_input(&right, &right_proof)?,
        mode,
        &event.parents,
    )?;
    drop((left, left_proof, right, right_proof));
    let step = prove::<MonetaryStep>(genesis, event, 0)?;
    compose::monetary_merge(&pair, &step, mode).map(Into::into)
}

/// Produce one continuation using the prior serialized proof as the only parent.
pub fn prove_fixture_event(
    genesis: &Genesis,
    event: &Event,
    parent: Option<(&[u8], &[u8])>,
) -> Result<FixtureProof, String> {
    match (event.action, event.parents.as_slice(), parent) {
        (Action::Mint, [], None) => prove::<MonetaryNote>(genesis, event, 0).map(Into::into),
        (Action::Pay, [claim], Some((verifier, proof))) => {
            let (authority, verified) = open_fixture_proof(verifier, proof, claim)?;
            let TrustedPreparedInput::BatchStark { proof, statement } = verified.as_input() else {
                return Err("expected verified FRI monetary batch".into());
            };
            let step = prove::<MonetaryStep>(genesis, event, 0)?;
            compose::monetary_advance(
                compose::Input {
                    proof,
                    verifier: authority.verifier(),
                    claim: statement,
                },
                &step,
            )
            .map(Into::into)
        }
        _ => Err("unsupported linear fixture action".into()),
    }
}

/// Prove a mint continuation and a chain of full monetary and settlement proofs.
pub fn run_monetary_prefix(layers: u32, amount: u64) -> Result<(), String> {
    let (genesis, fixture) = fixtures::linear(layers, amount).map_err(|e| format!("{e:?}"))?;
    let mut events = fixture.events.iter();
    let mint = events.next().ok_or("missing genesis event")?;
    let mut current =
        prove::<MonetaryNote>(&genesis, mint, 0).map_err(|e| format!("monetary mint: {e}"))?;
    current.report("monetary-mint", 0);
    import(&current, &mint.projected.claims[0])?;
    for (i, event) in events.enumerate() {
        let hop = i + 1;
        let start = Instant::now();
        let (authority, verified) = import(&current, &event.parents[0])?;
        let TrustedPreparedInput::BatchStark { proof, statement } = verified.as_input() else {
            return Err("expected verified FRI monetary batch".into());
        };
        let step =
            prove::<MonetaryStep>(&genesis, event, 0).map_err(|e| format!("payment {hop}: {e}"))?;
        step.report("monetary-transfer-step", hop);
        current = compose::monetary_advance(
            compose::Input {
                proof,
                verifier: authority.verifier(),
                claim: statement,
            },
            &step,
        )
        .map_err(|e| format!("compose payment {hop}: {e}"))?;
        drop((step, verified, authority));
        import(&current, &event.projected.claims[0])?;
        current.report("monetary-continuation", hop);
        println!(
            "stage=monetary-payment depth={hop} elapsed_us={}",
            start.elapsed().as_micros()
        );
    }
    println!("verified {layers} monetary FRI payments of {amount} units");
    Ok(())
}

const MAX_FIXTURE_PACKET: usize = 2 * 1024 * 1024;

fn encode_packet(
    note: &Certified<MonetaryNote>,
    claim: &NoteClaim,
    mode: ClaimStatement,
) -> Result<Vec<u8>, String> {
    if note.claim != mode.words(claim)? {
        return Err("verified statement differs from fixture projection".into());
    }
    let claim = claim
        .encode()
        .map_err(|e| format!("encode packet claim: {e:?}"))?;
    let header_len = 4 + claim.len();
    if note.proof_bytes.is_empty() || note.proof_bytes.len() > MAX_FIXTURE_PACKET - header_len {
        return Err("fixture proof exceeds packet bounds".into());
    }
    let mut packet = Vec::with_capacity(header_len + note.proof_bytes.len());
    packet.extend(mode.tag());
    packet.extend(claim);
    packet.extend(&note.proof_bytes);
    Ok(packet)
}

fn open_packet(
    verifier: &[u8],
    packet: &[u8],
    expected: &NoteClaim,
    profile: impl Into<ColdProfile>,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    let profile = profile.into();
    let mode = profile.statement;
    if packet.len() <= 4 + NoteClaim::LEN
        || packet.len() > MAX_FIXTURE_PACKET
        || !packet.starts_with(mode.tag())
    {
        return Err("unrecognized fixture continuation envelope".into());
    }
    let claim = NoteClaim::decode(&packet[4..4 + NoteClaim::LEN])
        .map_err(|e| format!("decode packet claim: {e:?}"))?;
    if claim != *expected {
        return Err("packet claim differs from fixture projection".into());
    }
    open_proof_words(
        verifier,
        &packet[4 + NoteClaim::LEN..],
        &mode.words(&claim)?,
        profile.fri,
    )
}

pub fn run_pay_ab(layers: u32, digest: bool) -> Result<(), String> {
    let mode = if digest {
        ClaimStatement::Digest
    } else {
        ClaimStatement::Full
    };
    let (genesis, fixture) = fixtures::linear(layers, 100).map_err(|e| format!("{e:?}"))?;
    let mut events = fixture.events.iter();
    let mint = events.next().ok_or("missing mint")?;
    let seed = prove_with_statement::<MonetaryNote>(&genesis, mint, 0, mode)?;
    let mut verifier = seed.verifier_bytes.clone();
    let mut packet = encode_packet(&seed, &mint.projected.claims[0], mode)?;
    drop(seed);
    for (i, event) in events.enumerate() {
        let hop = i + 1;
        let start = Instant::now();
        let (authority, verified) = open_packet(&verifier, &packet, &event.parents[0], mode)?;
        let input = imported_input(&authority, &verified)?;
        let step = prove_with_statement::<MonetaryStep>(&genesis, event, 0, mode)?;
        step.report("pay-ab-step", hop);
        let note = compose::monetary_advance_with_statement(input, &step, mode)?;
        drop((step, verified, authority));
        note.report("pay-ab-continuation", hop);
        packet = encode_packet(&note, &event.projected.claims[0], mode)?;
        verifier = note.verifier_bytes;
        open_packet(&verifier, &packet, &event.projected.claims[0], mode)?;
        println!(
            "stage=pay-ab-payment depth={hop} elapsed_us={} packet_bytes={}",
            start.elapsed().as_micros(),
            packet.len()
        );
    }
    println!(
        "verified {layers} PayV1 payments (statement_words={})",
        mode.width()
    );
    Ok(())
}

pub(super) fn imported_input<'a>(
    authority: &'a p3_recursion::artifact::TypedArtifactVerifier<
        crate::in_circuit_recursion::FriStarkConfig,
    >,
    verified: &'a p3_recursion::artifact::VerifiedArtifactProof<
        crate::in_circuit_recursion::FriStarkConfig,
    >,
) -> Result<compose::Input<'a>, String> {
    let TrustedPreparedInput::BatchStark { proof, statement } = verified.as_input() else {
        return Err("expected verified FRI monetary batch".into());
    };
    Ok(compose::Input {
        proof,
        verifier: authority.verifier(),
        claim: statement,
    })
}

/// Run the short monetary fixture with two independently advanced split tips.
pub fn run_monetary_fork(reverse: bool) -> Result<(), String> {
    build_monetary_fork(reverse, None, ClaimStatement::Full.into())
}

fn build_monetary_fork(
    reverse: bool,
    tips: Option<&Path>,
    profile: ColdProfile,
) -> Result<(), String> {
    use std::collections::BTreeMap;

    let mode = profile.statement;
    let genesis = fixtures::fork_genesis();
    let fixture = fixtures::build(reverse).map_err(|e| format!("{e:?}"))?;
    let mut live: BTreeMap<_, Certified<MonetaryNote>> = BTreeMap::new();
    for (index, event) in fixture.events.iter().enumerate() {
        if let (Action::Merge, Some(dir)) = (event.action, tips) {
            for (position, claim) in event.parents.iter().enumerate() {
                let tip = live
                    .get(&claim.output)
                    .ok_or("missing monetary branch tip")?;
                write_fixture_note(dir, &format!("tip-{position}"), tip, claim, mode)?;
            }
            println!("serialized both monetary tips (reverse={reverse})");
            return Ok(());
        }
        let parents = event
            .parents
            .iter()
            .map(|claim| {
                let note = live
                    .get(&claim.output)
                    .ok_or("missing monetary parent continuation")?;
                import_fork_note(note, claim, profile)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let inputs = parents
            .iter()
            .map(|(authority, verified)| imported_input(authority, verified))
            .collect::<Result<Vec<_>, String>>()?;
        let split_step = if event.action == Action::Split {
            let step = prove_split(&genesis, event, profile)?;
            step.report("monetary-fork-split-step", index);
            Some(step)
        } else {
            None
        };
        let mut outgoing = Vec::new();
        for (selected, claim) in event.projected.claims.iter().enumerate() {
            let note = match (inputs.as_slice(), split_step.as_ref()) {
                ([], None) if event.action == Action::Mint => {
                    prove_with_profile(&genesis, event, selected, profile)?
                }
                ([parent], Some(step)) => {
                    compose::monetary_split_projection(*parent, step, profile, selected)?
                }
                ([parent], None) => {
                    let step = prove_with_profile(&genesis, event, selected, profile)?;
                    compose::monetary_advance_with_statement(*parent, &step, profile)?
                }
                ([left, right], None) if event.action == Action::Merge => {
                    let pair = compose::monetary_pair(*left, *right, profile, &event.parents)?;
                    pair.report("monetary-fork-pair", index);
                    let step = prove_with_profile(&genesis, event, selected, profile)?;
                    compose::monetary_merge(&pair, &step, profile)?
                }
                _ => return Err("unregistered fork action".into()),
            };
            import_fork_note(&note, claim, profile)?;
            note.report(&format!("monetary-fork-{}-{selected}", event.label), index);
            outgoing.push((claim.output, note));
        }
        for parent in &event.parents {
            live.remove(&parent.output);
        }
        live.extend(outgoing);
    }
    if live.len() != 1 {
        return Err("monetary fork must finish with one continuation".into());
    }
    println!("verified monetary split, unequal fork, merge and re-spend (reverse={reverse})");
    Ok(())
}

fn import_fork_note(
    note: &Certified<MonetaryNote>,
    claim: &NoteClaim,
    profile: impl Into<ColdProfile>,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    let profile = profile.into();
    let packet = encode_packet(note, claim, profile.statement)?;
    open_packet(&note.verifier_bytes, &packet, claim, profile)
}

pub fn prepare_cold_merge(
    reverse: bool,
    dir: &Path,
    profile: impl Into<ColdProfile>,
) -> Result<(), String> {
    let profile = profile.into();
    report_cold_policy(profile.fri);
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    build_monetary_fork(reverse, Some(dir), profile)
}

fn write_fixture_note(
    dir: &Path,
    name: &str,
    note: &Certified<MonetaryNote>,
    claim: &NoteClaim,
    mode: ClaimStatement,
) -> Result<(), String> {
    fs::write(
        dir.join(format!("{name}.note")),
        encode_packet(note, claim, mode)?,
    )
    .map_err(|e| e.to_string())?;
    fs::write(dir.join(format!("{name}.verifier")), &note.verifier_bytes).map_err(|e| e.to_string())
}

fn read_fixture_note(
    dir: &Path,
    name: &str,
    claim: &NoteClaim,
    profile: ColdProfile,
) -> Result<
    (
        p3_recursion::artifact::TypedArtifactVerifier<crate::in_circuit_recursion::FriStarkConfig>,
        p3_recursion::artifact::VerifiedArtifactProof<crate::in_circuit_recursion::FriStarkConfig>,
    ),
    String,
> {
    use std::io::Read;
    let read = |suffix: &str| -> Result<Vec<u8>, String> {
        let mut bytes = Vec::new();
        fs::File::open(dir.join(format!("{name}.{suffix}")))
            .map_err(|e| e.to_string())?
            .take((MAX_FIXTURE_PACKET + 1) as u64)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        if bytes.len() > MAX_FIXTURE_PACKET {
            return Err("fixture file exceeds limit".into());
        }
        Ok(bytes)
    };
    open_packet(&read("verifier")?, &read("note")?, claim, profile)
}

fn report_cold_policy(policy: RecursionFriPolicy) {
    println!(
        "stage=cold-policy profile={} queries={} log_blowup={} max_log_arity={} commit_grinding_bits={} query_grinding_bits={}",
        policy.label, policy.num_queries, policy.log_blowup, policy.max_log_arity, policy.pow_bits, policy.pow_bits
    );
}

pub fn run_cold_merge(
    reverse: bool,
    tips: &Path,
    merged: &Path,
    profile: impl Into<ColdProfile>,
) -> Result<(), String> {
    let profile = profile.into();
    let mode = profile.statement;
    report_cold_policy(profile.fri);
    let start = Instant::now();
    let genesis = fixtures::fork_genesis();
    let fixture = fixtures::build(reverse).map_err(|e| format!("{e:?}"))?;
    let event = fixture.event("merge");
    let pair = super::measure_rss("cold-pair", || {
        let (left_authority, left) = read_fixture_note(tips, "tip-0", &event.parents[0], profile)?;
        let (right_authority, right) =
            read_fixture_note(tips, "tip-1", &event.parents[1], profile)?;
        compose::monetary_pair(
            imported_input(&left_authority, &left)?,
            imported_input(&right_authority, &right)?,
            profile,
            &event.parents,
        )
    })?;
    pair.report("cold-pair", 0);
    let step = super::measure_rss("cold-merge-step", || {
        prove_with_profile::<MonetaryStep>(&genesis, event, 0, profile)
    })?;
    step.report("cold-merge-step", 0);
    let note = super::measure_rss("cold-merge-link", || {
        compose::monetary_merge(&pair, &step, profile)
    })?;
    drop((pair, step));
    note.report("cold-merge-link", 0);
    fs::create_dir_all(merged).map_err(|e| e.to_string())?;
    write_fixture_note(merged, "merged", &note, &event.projected.claims[0], mode)?;
    println!(
        "stage=cold-merge-total elapsed_us={}",
        start.elapsed().as_micros()
    );
    Ok(())
}

pub fn run_cold_monetary_respend(
    reverse: bool,
    merged: &Path,
    profile: impl Into<ColdProfile>,
) -> Result<(), String> {
    let profile = profile.into();
    report_cold_policy(profile.fri);
    let start = Instant::now();
    let genesis = fixtures::fork_genesis();
    let fixture = fixtures::build(reverse).map_err(|e| format!("{e:?}"))?;
    let event = fixture.event("respend");
    let (authority, verified) = read_fixture_note(merged, "merged", &event.parents[0], profile)?;
    let step = prove_with_profile::<MonetaryStep>(&genesis, event, 0, profile)?;
    step.report("cold-respend-step", 0);
    let note = compose::monetary_advance_with_statement(
        imported_input(&authority, &verified)?,
        &step,
        profile,
    )?;
    drop((step, verified, authority));
    let expected = &event.projected.claims[0];
    import_fork_note(&note, expected, profile)?;
    note.report("cold-respend-link", 0);
    println!(
        "stage=cold-respend-total elapsed_us={}",
        start.elapsed().as_micros()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_statement_binds_the_canonical_packet_and_parent() {
        let (genesis, fixture) = fixtures::linear(2, 100).unwrap();
        let mode = ClaimStatement::Digest;
        let mint = &fixture.events[0];
        let seed = prove_with_statement::<MonetaryNote>(&genesis, mint, 0, mode).unwrap();
        let expected = mint.projected.claims[0];
        let packet = encode_packet(&seed, &expected, mode).unwrap();
        let (authority, proof) =
            open_packet(&seed.verifier_bytes, &packet, &expected, mode).unwrap();
        assert_eq!(seed.claim.len(), 8);
        let wrong_policy = ColdProfile {
            fri: RecursionFriPolicy::pq_120(),
            ..mode.into()
        };
        assert!(open_packet(&seed.verifier_bytes, &packet, &expected, wrong_policy).is_err());
        assert!(open_packet(
            &seed.verifier_bytes,
            &packet,
            &expected,
            ClaimStatement::Full
        )
        .is_err());
        // Even if the expected claim changes with the packet header, the
        // artifact must verify against the digest of the newly claimed bytes.
        let mut changed = expected;
        changed.commitment[0] ^= 1;
        let mut changed_packet = packet;
        changed_packet[4..4 + NoteClaim::LEN].copy_from_slice(&changed.encode().unwrap());
        assert!(open_packet(&seed.verifier_bytes, &changed_packet, &changed, mode).is_err());

        let second =
            prove_with_statement::<MonetaryStep>(&genesis, &fixture.events[2], 0, mode).unwrap();
        let wrong = compose::monetary_advance_with_statement(
            imported_input(&authority, &proof).unwrap(),
            &second,
            mode,
        );
        assert!(matches!(wrong, Err(error) if error.starts_with("run linked circuit:")));
    }

    #[test]
    fn digest_split_projections_bind_to_their_canonical_pair_slots() {
        let mode = ClaimStatement::Digest;
        let genesis = fixtures::fork_genesis();
        let fixture = fixtures::build(false).unwrap();
        let mint =
            prove_with_statement::<MonetaryNote>(&genesis, fixture.event("authority"), 0, mode)
                .unwrap();
        let pay = prove_with_statement(&genesis, fixture.event("pay"), 0, mode).unwrap();
        let parent = compose::monetary_advance_with_statement(mint.input(), &pay, mode).unwrap();
        let split = fixture.event("split");
        let step = prove_split(&genesis, split, mode.into()).unwrap();
        assert_eq!(step.claim.len(), 3 * mode.width());
        let project =
            |slot| compose::monetary_split_projection(parent.input(), &step, mode, slot).unwrap();
        let left = project(0);
        let right = project(1);
        let claims = &split.projected.claims;
        import_fork_note(&left, &claims[0], mode).unwrap();
        import_fork_note(&right, &claims[1], mode).unwrap();
        assert!(import_fork_note(&left, &claims[1], mode).is_err());

        let pair = compose::monetary_pair(left.input(), right.input(), mode, claims).unwrap();
        let expected: Vec<_> = claims
            .iter()
            .flat_map(|claim| mode.words(claim).unwrap())
            .collect();
        assert_eq!(pair.claim, expected);
        let swapped = compose::monetary_pair(right.input(), left.input(), mode, claims);
        assert!(matches!(swapped, Err(error) if error.starts_with("run linked circuit:")));
        let reversed_claims = [claims[1], claims[0]];
        let reversed = compose::monetary_pair(right.input(), left.input(), mode, &reversed_claims);
        assert!(
            matches!(reversed, Err(error) if error == "monetary pair is not canonically ordered")
        );
    }

    #[test]
    fn monetary_circuit_rejects_changed_amount() {
        let (genesis, mut fixture) = fixtures::linear(1, 65_537).unwrap();
        let step = prove::<MonetaryStep>(&genesis, &fixture.events[1], 0).unwrap();
        assert_eq!(step.claim.len(), 2 * CLAIM_WORDS);
        fixture.events[1].outputs[0].note.amount += 1;
        let result = prove::<MonetaryStep>(&genesis, &fixture.events[1], 0);
        assert!(matches!(result, Err(error) if error.starts_with("monetary relation:")));
    }

    #[test]
    fn monetary_circuit_rejects_a_changed_history_sibling() {
        let (genesis, fixture) = fixtures::linear(1, 100).unwrap();
        let mut circuit = build_relation(
            &genesis,
            &fixture.events[1],
            &[0],
            ClaimStatement::Full,
            ExternalIdPacking::U8,
        )
        .unwrap();
        // The record allocates two native targets per root, then the path index
        // and sibling digests. Change the witness after native validation.
        let first_sibling = fc_boundary::pcd::BlockEntryV1::LEN - 64 + 4 + 1;
        circuit.witness[first_sibling] += FriChallenge::ONE;
        let compiled = prepared::prepare_exports(circuit.builder, &circuit.exports, true).unwrap();
        let mut runner = compiled.circuit.runner();
        runner.set_private_inputs(&circuit.witness).unwrap();
        assert!(runner.run().is_err());
    }

    #[test]
    fn monetary_composition_rejects_a_different_verified_parent() {
        let (genesis, fixture) = fixtures::linear(2, 100).unwrap();
        let seed = prove::<MonetaryNote>(&genesis, &fixture.events[0], 0).unwrap();
        let second_step = prove::<MonetaryStep>(&genesis, &fixture.events[2], 0).unwrap();
        let result = compose::monetary_advance(seed.input(), &second_step);
        assert!(matches!(result, Err(error) if error.starts_with("run linked circuit:")));
    }
}
