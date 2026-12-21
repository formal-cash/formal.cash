use std::{collections::HashMap, time::Instant};

use fc_boundary::pcd::{BlockEntryV1, EventFactV1};
use fc_boundary::{unpack_koala_root, KoalaRoot, DOMAIN_MERKLE_LEAF, DOMAIN_OPRET};
use p3_circuit::{CircuitBuilder, ExprId, StatementExport};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};

use crate::in_circuit_recursion::{FriChallenge, FriVal, P2_REC_CFG};
use crate::pcd::application::ANCHOR_VERSION;
use crate::pcd::fixtures::{build, Event, CHECKPOINT, CONTEXT};
use crate::pcd::settlement::{
    u32_words, HistoryOpening, Path, TreeKind, HASH_BLOCK, HASH_FACT, HASH_MONETARY,
};

use super::{prepared, Certified};

pub(super) type Digest = [ExprId; 2];

#[derive(Clone, Copy, Default)]
pub enum ExternalIdPacking {
    #[default]
    U8,
    U16,
}

pub(super) struct BudgetCircuit {
    pub(super) builder: CircuitBuilder<FriChallenge>,
    pub(super) witness: Vec<FriChallenge>,
    pub(super) exports: Vec<StatementExport>,
    pub(super) statement: Vec<FriVal>,
    permutations: usize,
    id_packing: ExternalIdPacking,
    id_words: HashMap<[ExprId; 2], ExprId>,
}

pub(super) struct AuthenticatedPaths {
    pub(super) fact: Vec<ExprId>,
    pub(super) anchor: Digest,
    pub(super) current_root: Digest,
    pub(super) parent_entries: Vec<HistoryTargets>,
    event_root: Digest,
}

pub(super) struct HistoryTargets {
    pub(super) bytes: Vec<ExprId>,
    pub(super) previous_prefix: Digest,
    event_root: Digest,
}

impl BudgetCircuit {
    pub(super) fn new() -> Self {
        Self::with_id_packing(ExternalIdPacking::default())
    }

    pub(super) fn with_id_packing(id_packing: ExternalIdPacking) -> Self {
        Self {
            builder: prepared::builder(),
            witness: Vec::new(),
            exports: Vec::new(),
            statement: Vec::new(),
            permutations: 0,
            id_packing,
            id_words: HashMap::new(),
        }
    }

    pub(super) fn constant(&mut self, value: u32) -> ExprId {
        self.builder.define_const(FriChallenge::from_u32(value))
    }

    pub(super) fn constants(&mut self, bytes: &[u8]) -> Vec<ExprId> {
        bytes
            .iter()
            .map(|&byte| self.constant(u32::from(byte)))
            .collect()
    }

    pub(super) fn input(&mut self, value: FriChallenge) -> ExprId {
        self.witness.push(value);
        self.builder.alloc_private_input("settlement witness")
    }

    pub(super) fn bytes(&mut self, value: &[u8]) -> Result<Vec<ExprId>, String> {
        value
            .iter()
            .map(|&byte| {
                let target = self.input(FriChallenge::from_u8(byte));
                self.builder
                    .decompose_to_bits::<FriVal>(target, 8)
                    .map_err(|e| e.to_string())?;
                Ok(target)
            })
            .collect()
    }

    pub(super) fn external_id(&mut self, value: &[u8]) -> Result<Vec<ExprId>, String> {
        assert_eq!(value.len(), 32, "fixed external ID width");
        if matches!(self.id_packing, ExternalIdPacking::U8) {
            return self.bytes(value);
        }
        let radix = self.constant(256);
        let mut bytes = Vec::with_capacity(value.len());
        for chunk in value.chunks_exact(2) {
            let word = self.input(FriChallenge::from_u16(u16::from_le_bytes([
                chunk[0], chunk[1],
            ])));
            let bits = self
                .builder
                .decompose_to_bits::<FriVal>(word, 16)
                .map_err(|e| e.to_string())?;
            let high = self
                .builder
                .reconstruct_index_from_bits::<FriVal>(&bits[8..])
                .map_err(|e| e.to_string())?;
            let shifted = self.builder.mul(high, radix);
            let low = self.builder.sub(word, shifted);
            self.id_words.insert([low, high], word);
            bytes.extend([low, high]);
        }
        Ok(bytes)
    }

    pub(super) fn equal(&mut self, left: &[ExprId], right: &[ExprId]) {
        assert_eq!(left.len(), right.len(), "fixed settlement schema");
        for (&left, &right) in left.iter().zip(right) {
            if left != right {
                let difference = self.builder.sub(left, right);
                let negative = self.builder.sub(ExprId::ZERO, left);
                let zero = self.builder.add(left, negative);
                self.builder.connect(difference, zero);
            }
        }
    }

    pub(super) fn equal_bytes(&mut self, left: &[ExprId], expected: &[u8]) {
        let expected = self.constants(expected);
        self.equal(left, &expected);
    }

    pub(super) fn equal_external_id(&mut self, left: &[ExprId], right: &[ExprId]) {
        assert_eq!(
            (left.len(), right.len()),
            (32, 32),
            "fixed external ID width"
        );
        for (left, right) in left.chunks_exact(2).zip(right.chunks_exact(2)) {
            match (self.id_words.get(left), self.id_words.get(right)) {
                (Some(&left), Some(&right)) => self.equal(&[left], &[right]),
                _ => self.equal(left, right),
            }
        }
    }

    fn digest_values(digest: KoalaRoot) -> Result<[FriChallenge; 2], String> {
        if !digest.is_canonical() {
            return Err("noncanonical Poseidon2 digest".into());
        }
        let limbs = digest.limbs.map(FriVal::from_u32);
        let pack = |words| {
            FriChallenge::from_basis_coefficients_slice(words).ok_or("expected four digest words")
        };
        Ok([pack(&limbs[..4])?, pack(&limbs[4..])?])
    }

    fn field_digest(&mut self, digest: KoalaRoot) -> Result<Digest, String> {
        Ok(Self::digest_values(digest)?.map(|value| self.input(value)))
    }

    pub(super) fn encoded_field_digest(&mut self, bytes: &[u8; 32]) -> Result<Digest, String> {
        self.field_digest(unpack_koala_root(bytes).ok_or("noncanonical Poseidon2 digest")?)
    }

    fn pack_words(&mut self, words: &[ExprId]) -> Result<Vec<ExprId>, String> {
        words
            .chunks_exact(4)
            .map(|chunk| {
                self.builder
                    .recompose_base_coeffs_to_ext_via_alu::<FriVal>(chunk)
                    .map_err(|e| e.to_string())
            })
            .collect()
    }

    pub(super) fn digest_bytes(&mut self, digest: Digest) -> Result<Vec<ExprId>, String> {
        // V1 hashes serialized bytes. Use canonical field decomposition only
        // when a digest crosses into one of those preimages or a wire claim.
        let mut bytes = Vec::with_capacity(32);
        for word in digest {
            let limbs = self
                .builder
                .decompose_ext_to_base_coeffs_with_coeff_lookups::<FriVal>(word)
                .map_err(|e| e.to_string())?;
            for limb in limbs {
                let bits = self
                    .builder
                    .decompose_to_bits::<FriVal>(limb, 31)
                    .map_err(|e| e.to_string())?;
                for chunk in bits.chunks(8) {
                    let mut digit = ExprId::ZERO;
                    for &bit in chunk.iter().rev() {
                        let two = self.constant(2);
                        digit = self.builder.mul_add(digit, two, bit);
                    }
                    bytes.push(digit);
                }
            }
        }
        Ok(bytes)
    }

    pub(super) fn hash_bytes(&mut self, domain: u32, bytes: &[ExprId]) -> Result<Digest, String> {
        let radix = self.constant(256);
        let length = u32_words(bytes.len() as u32);
        let mut words = length.map(|word| self.constant(word)).to_vec();
        for chunk in bytes.chunks(2) {
            words.push(match chunk {
                [low, high] => match self.id_words.get(&[*low, *high]) {
                    Some(&word) => word,
                    None => self.builder.mul_add(*high, radix, *low),
                },
                [low] => *low,
                _ => unreachable!(),
            });
        }
        let payload_words = words.len();
        let mut preimage = vec![self.constant(domain), self.constant(payload_words as u32)];
        preimage.extend(words);
        preimage.resize(preimage.len().next_multiple_of(8), ExprId::ZERO);
        let packed = self.pack_words(&preimage)?;
        self.sponge(&packed)
    }

    fn sponge(&mut self, rate: &[ExprId]) -> Result<Digest, String> {
        self.permutations += rate.len() / 2;
        let mut digest = [ExprId::ZERO; 2];
        for (index, rate) in rate.chunks_exact(2).enumerate() {
            let state = self
                .builder
                .add_poseidon2_perm_for_challenger(
                    P2_REC_CFG,
                    index == 0,
                    &[Some(rate[0]), Some(rate[1]), None, None],
                    0,
                )
                .map_err(|e| e.to_string())?;
            digest.copy_from_slice(&state[..2]);
        }
        Ok(digest)
    }

    fn path(&mut self, kind: TreeKind, path: &Path, mut leaf: Digest) -> Result<Digest, String> {
        if path.count > kind.capacity()
            || path.index >= path.count
            || path.siblings.len() != kind.depth()
        {
            return Err("fixture path bounds".into());
        }
        let index = self.input(FriChallenge::from_u32(path.index));
        let expected = self.constant(path.index);
        self.equal(&[index], &[expected]);
        let directions = self
            .builder
            .decompose_to_bits::<FriVal>(index, kind.depth())
            .map_err(|e| e.to_string())?;
        // Prepend the two-word domain/length header, then preserve exact left/right order.
        for (sibling, bit) in path.siblings.iter().zip(directions) {
            let sibling = self.field_digest(*sibling)?;
            let left: Digest =
                std::array::from_fn(|i| self.builder.select(bit, sibling[i], leaf[i]));
            let right: Digest =
                std::array::from_fn(|i| self.builder.select(bit, leaf[i], sibling[i]));
            // Digest limbs are packed four per extension element. Split them only to
            // accommodate the two-word prefix crossing a packing boundary.
            let mut words = vec![self.constant(kind.node_domain()), self.constant(16)];
            for &packed in left.iter().chain(&right) {
                words.extend(
                    self.builder
                        .decompose_ext_to_base_coeffs_with_coeff_lookups::<FriVal>(packed)
                        .map_err(|e| e.to_string())?,
                );
            }
            words.resize(24, ExprId::ZERO);
            let encoded = self.pack_words(&words)?;
            leaf = self.sponge(&encoded)?;
        }
        let mut words = vec![self.constant(kind.root_domain()), self.constant(10)];
        words.extend(u32_words(path.count).map(|word| self.constant(word)));
        let mut packed = self.pack_words(&words)?;
        packed.extend(leaf);
        packed.push(ExprId::ZERO);
        self.sponge(&packed)
    }

    fn export_digest(&mut self, digest: Digest, expected: KoalaRoot) {
        self.exports.extend(digest.map(StatementExport::Extension));
        self.statement.extend(expected.limbs.map(FriVal::from_u32));
    }

    fn history(&mut self, opening: &HistoryOpening) -> Result<(HistoryTargets, Digest), String> {
        let bytes = opening.entry.encode().map_err(|e| format!("{e:?}"))?;
        let mut targets = self.bytes(&bytes[..5])?;
        targets.extend(self.external_id(&opening.entry.block_id)?);
        targets.extend(self.bytes(&bytes[37..41])?);
        let previous_prefix = self.field_digest(opening.entry.previous_prefix)?;
        targets.extend(self.digest_bytes(previous_prefix)?);
        targets.extend(self.bytes(&bytes[73..77])?);
        let event_root = self.field_digest(opening.entry.event_root)?;
        targets.extend(self.digest_bytes(event_root)?);
        self.equal_bytes(&targets[..5], &bytes[..5]);
        // History indices are relative to the pinned checkpoint.
        let height = CHECKPOINT
            .height
            .checked_add(1)
            .and_then(|h| h.checked_add(opening.path.index))
            .ok_or("history height overflow")?;
        self.equal_bytes(&targets[37..41], &height.to_le_bytes());
        if opening.path.index == 0 {
            let checkpoint = self.constant_digest(CHECKPOINT.prefix())?;
            self.equal(&previous_prefix, &checkpoint);
        }
        let leaf = self.hash_bytes(HASH_BLOCK, &targets)?;
        let root = self.path(TreeKind::History, &opening.path, leaf)?;
        Ok((
            HistoryTargets {
                bytes: targets,
                previous_prefix,
                event_root,
            },
            root,
        ))
    }

    pub(super) fn constant_digest(&mut self, digest: KoalaRoot) -> Result<Digest, String> {
        Ok(Self::digest_values(digest)?.map(|value| self.builder.define_const(value)))
    }

    fn fact(&mut self, bytes: &[u8; EventFactV1::LEN]) -> Result<(Vec<ExprId>, Digest), String> {
        let mut fact = self.bytes(&bytes[..5])?;
        fact.extend(self.external_id(&bytes[5..37])?);
        fact.extend(self.bytes(&bytes[37..45])?);
        fact.extend(self.external_id(&bytes[45..77])?);
        let anchor = self.encoded_field_digest(bytes[77..109].try_into().expect("anchor width"))?;
        fact.extend(self.digest_bytes(anchor)?);
        fact.extend(self.bytes(&bytes[109..110])?);
        for offset in [110, 147] {
            fact.extend(self.external_id(&bytes[offset..offset + 32])?);
            fact.extend(self.bytes(&bytes[offset + 32..offset + 37])?);
        }
        Ok((fact, anchor))
    }

    pub(super) fn authenticate(&mut self, event: &Event) -> Result<AuthenticatedPaths, String> {
        let opening = &event.projected.settlement;
        opening
            .verify(CHECKPOINT, event.tip, &event.parent_points)
            .map_err(|e| format!("{e:?}"))?;
        let (entry, current_root) = self.history(&opening.current)?;
        let mut parent_entries = Vec::with_capacity(event.parents.len());
        let mut blocks = vec![(opening.current.path.index, entry.bytes.clone())];
        for slot in &opening.parents {
            let (bytes, root) = self.history(slot)?;
            self.equal(&root, &current_root);
            for (_, other) in blocks.iter().filter(|(index, _)| *index == slot.path.index) {
                self.equal(&bytes.bytes, other);
            }
            blocks.push((slot.path.index, bytes.bytes.clone()));
            parent_entries.push(bytes);
        }

        let fact_record = opening.fact.encode().map_err(|e| format!("{e:?}"))?;
        debug_assert_eq!(fact_record.len(), EventFactV1::LEN);
        debug_assert_eq!(entry.bytes.len(), BlockEntryV1::LEN);
        let (fact, anchor) = self.fact(&fact_record)?;
        self.equal_bytes(&fact[..4], b"FCE1");
        self.equal(&fact[4..5], &entry.bytes[4..5]);
        self.equal_external_id(&fact[5..37], &entry.bytes[5..37]);
        self.equal(&fact[37..41], &entry.bytes[37..41]);
        self.equal_bytes(&fact[41..45], &opening.fact.tx_position.to_le_bytes());
        self.equal_bytes(&entry.bytes[73..77], &opening.event.count.to_le_bytes());
        self.equal_bytes(&fact[109..110], &[event.spent.len() as u8]);
        if event.spent.len() == 1 {
            self.equal_bytes(&fact[147..], &[0; 37]);
        }
        let leaf = self.hash_bytes(HASH_FACT, &fact)?;
        let event_root = self.path(TreeKind::Event, &opening.event, leaf)?;
        self.equal(&entry.event_root, &event_root);
        Ok(AuthenticatedPaths {
            fact,
            anchor,
            current_root,
            parent_entries,
            event_root,
        })
    }

    pub(super) fn asset_map(
        &mut self,
        expected_anchor: Digest,
        asset: &[ExprId],
        transition_bytes: &[ExprId],
    ) -> Result<(), String> {
        let mut leaf = self.constants(&[DOMAIN_MERKLE_LEAF]);
        leaf.extend_from_slice(asset);
        leaf.extend_from_slice(transition_bytes);
        let map_root = self.hash_bytes(HASH_MONETARY, &leaf)?;
        let root_bytes = self.digest_bytes(map_root)?;
        let mut anchor = self.constants(&[DOMAIN_OPRET]);
        anchor.extend(self.constants(&ANCHOR_VERSION.to_le_bytes()));
        anchor.extend(root_bytes);
        let hash = self.hash_bytes(HASH_MONETARY, &anchor)?;
        self.equal(&expected_anchor, &hash);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcd::settlement::hash_bytes;

    #[test]
    fn external_id_packing_preserves_both_preimage_alignments_and_checks_range() {
        let mut id = [0xff; 32];
        id[14..18].copy_from_slice(&[0, 0x80, 0xff, 0]);
        for packing in [ExternalIdPacking::U8, ExternalIdPacking::U16] {
            let mut circuit = BudgetCircuit::with_id_packing(packing);
            let targets = circuit.external_id(&id).unwrap();
            let mut odd = circuit.constants(&[1]);
            odd.extend_from_slice(&targets);
            let mut odd_bytes = vec![1];
            odd_bytes.extend_from_slice(&id);
            for (targets, bytes) in [(&targets[..], &id[..]), (&odd[..], &odd_bytes[..])] {
                let digest = circuit.hash_bytes(HASH_FACT, targets).unwrap();
                let expected = circuit
                    .constant_digest(hash_bytes(HASH_FACT, bytes))
                    .unwrap();
                circuit.equal(&digest, &expected);
            }
            let prepared = prepared::prepare(circuit.builder, &[], true).unwrap();
            let mut runner = prepared.circuit.runner();
            runner.set_private_inputs(&circuit.witness).unwrap();
            assert!(runner.run().is_ok());
            let increment = match packing {
                ExternalIdPacking::U8 => 1 << 8,
                ExternalIdPacking::U16 => 1 << 16,
            };
            circuit.witness[0] += FriChallenge::from_u32(increment);
            let mut runner = prepared.circuit.runner();
            runner.set_private_inputs(&circuit.witness).unwrap();
            assert!(runner.run().is_err());
        }
    }
}

pub(super) fn run() -> Result<(), String> {
    let forward = build(false).map_err(|e| format!("build forward fixture: {e:?}"))?;
    let reverse = build(true).map_err(|e| format!("build reverse fixture: {e:?}"))?;
    for (stage, event) in [
        ("paths-mint", forward.event("authority")),
        ("paths-pay", forward.event("pay")),
        ("paths-split", forward.event("split")),
        ("paths-merge-forward", forward.event("merge")),
        ("paths-merge-reverse", reverse.event("merge")),
    ] {
        super::measure_rss(stage, || prove_paths(stage, event))?;
    }
    Ok(())
}

fn prove_paths(stage: &str, event: &Event) -> Result<(), String> {
    let start = Instant::now();
    let opening = &event.projected.settlement;
    let mut circuit = BudgetCircuit::new();
    let paths = circuit.authenticate(event)?;
    let fact = &paths.fact;
    circuit.export_digest(paths.current_root, event.tip.prefix);
    for (parent, entry) in event.parent_points.iter().zip(&paths.parent_entries) {
        let prefix = circuit.constant_digest(parent.prefix)?;
        circuit.equal(&entry.previous_prefix, &prefix);
        circuit.export_digest(paths.current_root, event.tip.prefix);
    }
    for (spent, &slot) in event.spent.iter().zip(&event.projected.wire_slots) {
        let start = 110 + 37 * usize::from(slot);
        circuit.equal_bytes(&fact[start..start + 32], &spent.txid);
        circuit.equal_bytes(&fact[start + 32..start + 36], &spent.vout.to_le_bytes());
        circuit.equal_bytes(&fact[start + 36..start + 37], &[1]);
    }
    circuit.export_digest(paths.event_root, opening.current.entry.event_root);
    let path_permutations = circuit.permutations;
    let asset = circuit.constants(&CONTEXT.asset);
    let digest = circuit.constants(&event.projected.transition_digest);
    circuit.asset_map(paths.anchor, &asset, &digest)?;
    let asset_permutations = circuit.permutations - path_permutations;

    let prepared = prepared::prepare_exports(circuit.builder, &circuit.exports, true)?;
    let preparation = start.elapsed();
    let start = Instant::now();
    let mut runner = prepared.circuit.runner();
    runner
        .set_private_inputs(&circuit.witness)
        .map_err(|e| e.to_string())?;
    let traces = runner
        .run()
        .map_err(|e| format!("settlement circuit: {e}"))?;
    let proof = prepared.prover.prove(&traces).map_err(|e| e.to_string())?;
    let proof = Certified::<()>::checked(
        proof,
        prepared.prover.verifier(),
        circuit.statement,
        preparation,
        start.elapsed(),
    )?;
    proof.report(stage, 0);
    let history_paths = 1 + opening.parents.len();
    let compressions = history_paths * TreeKind::History.depth() + TreeKind::Event.depth();
    let binding_permutations = 2 * (history_paths + 1);
    let leaf_permutations = path_permutations - 3 * compressions - binding_permutations;
    println!(
        "stage={stage} history_paths={history_paths} event_paths=1 compressions={compressions} node_permutations={} leaf_permutations={leaf_permutations} root_binding_permutations={binding_permutations} asset_permutations={asset_permutations} wire_slots={:?}",
        3 * compressions, event.projected.wire_slots,
    );
    Ok(())
}
