//! Deterministic projection of a caller-validated, checkpoint-relative chain.

use std::collections::BTreeSet;

use fc_air::{poseidon2_permute, Kb};
use fc_boundary::pcd::{
    BlockEntryV1, Consumed, EventFactV1, Network, EVENT_CAPACITY, EVENT_DEPTH, HISTORY_CAPACITY,
    HISTORY_DEPTH,
};
use fc_boundary::{extract_unique_opret, CoinKind, Hash32, KoalaRoot, ZcashOutpoint};
use fc_csv::ZcashV7Tx;

pub const HASH_FACT: u32 = 1;
pub const HASH_BLOCK: u32 = 2;
pub const HASH_CHECKPOINT: u32 = 3;
pub const HASH_EVENT_ID: u32 = 4;
pub const HASH_TRANSITION: u32 = 5;
pub const HASH_EVENT_EMPTY: u32 = 6;
pub const HASH_HISTORY_EMPTY: u32 = 7;
pub const HASH_EVENT_NODE: u32 = 8;
pub const HASH_HISTORY_NODE: u32 = 9;
pub const HASH_EVENT_ROOT: u32 = 10;
pub const HASH_HISTORY_ROOT: u32 = 11;
pub const HASH_MONETARY: u32 = 12;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettlementError {
    Capacity,
    Chain,
    Duplicate,
    Position,
    Encoding,
    Membership,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub network: Network,
    pub height: u32,
    pub block_id: Hash32,
}

impl Checkpoint {
    pub fn prefix(self) -> KoalaRoot {
        let mut bytes = vec![self.network as u8];
        bytes.extend(self.height.to_le_bytes());
        bytes.extend(self.block_id);
        hash_bytes(HASH_CHECKPOINT, &bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainPoint {
    pub height: u32,
    pub prefix: KoalaRoot,
}

/// Transaction effects and block metadata obtained from a validated source.
/// Appending a block does not perform Zcash consensus or signature verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedBlock {
    pub network: Network,
    pub height: u32,
    pub block_id: Hash32,
    pub previous_block: Hash32,
    pub transactions: Vec<ZcashV7Tx>,
}

pub trait CanonicalChain {
    fn checkpoint(&self) -> Checkpoint;
    fn tip(&self) -> ChainPoint;
    fn canonical_point(&self, height: u32) -> Option<ChainPoint>;
    fn has_spend_since_checkpoint(&self, outpoint: &ZcashOutpoint) -> bool;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeKind {
    Event,
    History,
}

impl TreeKind {
    pub const fn depth(self) -> usize {
        match self {
            Self::Event => EVENT_DEPTH,
            Self::History => HISTORY_DEPTH,
        }
    }

    pub const fn capacity(self) -> u32 {
        match self {
            Self::Event => EVENT_CAPACITY,
            Self::History => HISTORY_CAPACITY,
        }
    }

    fn empty_domain(self) -> u32 {
        match self {
            Self::Event => HASH_EVENT_EMPTY,
            Self::History => HASH_HISTORY_EMPTY,
        }
    }

    pub const fn node_domain(self) -> u32 {
        match self {
            Self::Event => HASH_EVENT_NODE,
            Self::History => HASH_HISTORY_NODE,
        }
    }

    pub const fn root_domain(self) -> u32 {
        match self {
            Self::Event => HASH_EVENT_ROOT,
            Self::History => HASH_HISTORY_ROOT,
        }
    }
}

/// A packed preimage starts with a domain and word count, followed by rate-8
/// blocks. The final block is zero-padded and each block overwrites the rate.
/// Digests are the eight rate words after the final permutation.
pub fn hash_words(domain: u32, words: &[u32]) -> KoalaRoot {
    let mut preimage = vec![domain, words.len() as u32];
    preimage.extend_from_slice(words);
    let mut state = [Kb::ZERO; 16];
    for chunk in preimage.chunks(8) {
        for (i, element) in state[..8].iter_mut().enumerate() {
            *element = Kb::new(chunk.get(i).copied().unwrap_or(0));
        }
        poseidon2_permute(&mut state);
    }
    KoalaRoot {
        limbs: std::array::from_fn(|i| state[i].as_u32()),
    }
}

pub fn byte_words(bytes: &[u8]) -> Vec<u32> {
    let mut words = u32_words(bytes.len() as u32).to_vec();
    words.extend(bytes.chunks(2).map(|chunk| {
        u32::from(u16::from_le_bytes([
            chunk[0],
            chunk.get(1).copied().unwrap_or(0),
        ]))
    }));
    words
}

pub fn hash_bytes(domain: u32, bytes: &[u8]) -> KoalaRoot {
    hash_words(domain, &byte_words(bytes))
}

pub fn u32_words(value: u32) -> [u32; 2] {
    [value & 0xffff, value >> 16]
}

fn node(kind: TreeKind, left: KoalaRoot, right: KoalaRoot) -> KoalaRoot {
    let mut words = [0; 16];
    words[..8].copy_from_slice(&left.limbs);
    words[8..].copy_from_slice(&right.limbs);
    hash_words(kind.node_domain(), &words)
}

fn bind_root(kind: TreeKind, root: KoalaRoot, count: u32) -> KoalaRoot {
    let mut words = [0; 10];
    words[..2].copy_from_slice(&u32_words(count));
    words[2..].copy_from_slice(&root.limbs);
    hash_words(kind.root_domain(), &words)
}

pub fn fact_leaf(fact: &EventFactV1) -> Result<KoalaRoot, SettlementError> {
    Ok(hash_bytes(
        HASH_FACT,
        &fact.encode().map_err(|_| SettlementError::Encoding)?,
    ))
}

pub fn block_leaf(entry: &BlockEntryV1) -> Result<KoalaRoot, SettlementError> {
    Ok(hash_bytes(
        HASH_BLOCK,
        &entry.encode().map_err(|_| SettlementError::Encoding)?,
    ))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub index: u32,
    pub count: u32,
    pub siblings: Vec<KoalaRoot>,
}

impl Path {
    pub fn root(&self, kind: TreeKind, mut leaf: KoalaRoot) -> Result<KoalaRoot, SettlementError> {
        if self.count > kind.capacity()
            || self.index >= self.count
            || self.siblings.len() != kind.depth()
            || !leaf.is_canonical()
            || self.siblings.iter().any(|root| !root.is_canonical())
        {
            return Err(SettlementError::Membership);
        }
        for (level, &sibling) in self.siblings.iter().enumerate() {
            leaf = if (self.index >> level) & 1 == 0 {
                node(kind, leaf, sibling)
            } else {
                node(kind, sibling, leaf)
            };
        }
        Ok(bind_root(kind, leaf, self.count))
    }
}

#[derive(Clone)]
struct Tree {
    kind: TreeKind,
    empty: Vec<KoalaRoot>,
    // Dense prefixes only. The suffix at each level has the canonical empty digest.
    levels: Vec<Vec<KoalaRoot>>,
}

impl Tree {
    fn new(kind: TreeKind) -> Self {
        let mut empty = vec![hash_words(kind.empty_domain(), &[])];
        for level in 0..kind.depth() {
            empty.push(node(kind, empty[level], empty[level]));
        }
        Self {
            kind,
            empty,
            levels: vec![Vec::new(); kind.depth() + 1],
        }
    }

    fn count(&self) -> u32 {
        self.levels[0].len() as u32
    }

    fn get(&self, level: usize, index: usize) -> KoalaRoot {
        self.levels[level]
            .get(index)
            .copied()
            .unwrap_or(self.empty[level])
    }

    fn root(&self) -> KoalaRoot {
        bind_root(self.kind, self.get(self.kind.depth(), 0), self.count())
    }

    fn append(&mut self, leaf: KoalaRoot) -> Result<(), SettlementError> {
        if self.count() == self.kind.capacity() {
            return Err(SettlementError::Capacity);
        }
        let mut index = self.count() as usize;
        self.levels[0].push(leaf);
        for level in 0..self.kind.depth() {
            let left = self.get(level, index & !1);
            let right = self.get(level, index | 1);
            index >>= 1;
            let parent = node(self.kind, left, right);
            match self.levels[level + 1].get_mut(index) {
                Some(slot) => *slot = parent,
                None => self.levels[level + 1].push(parent),
            }
        }
        Ok(())
    }

    fn path(&self, index: u32) -> Result<Path, SettlementError> {
        if index >= self.count() {
            return Err(SettlementError::Position);
        }
        let siblings = (0..self.kind.depth())
            .map(|level| self.get(level, ((index as usize) >> level) ^ 1))
            .collect();
        Ok(Path {
            index,
            count: self.count(),
            siblings,
        })
    }
}

pub fn project_fact(block: &ValidatedBlock, position: u32, tx: &ZcashV7Tx) -> Option<EventFactV1> {
    project_transaction(block.network, block.block_id, block.height, position, tx)
}

pub(super) fn project_transaction(
    network: Network,
    block_id: Hash32,
    height: u32,
    position: u32,
    tx: &ZcashV7Tx,
) -> Option<EventFactV1> {
    let unique_opret = extract_unique_opret(&tx.outputs)?;
    let mut carriers = tx
        .inputs
        .iter()
        .filter(|(_, kind)| *kind == CoinKind::PqBonsai);
    let make_slot = |&(outpoint, kind): &(ZcashOutpoint, CoinKind)| Consumed { outpoint, kind };
    let first = make_slot(carriers.next()?);
    let second = carriers.next().map(make_slot);
    if carriers.next().is_some() || second.is_some_and(|slot| slot.outpoint == first.outpoint) {
        return None;
    }
    Some(EventFactV1 {
        network,
        block_id,
        height,
        tx_position: position,
        txid: tx.txid,
        unique_opret,
        consumed: [Some(first), second],
    })
}

#[derive(Clone)]
struct IndexedBlock {
    block: ValidatedBlock,
    entry: BlockEntryV1,
    events: Vec<EventFactV1>,
    event_tree: Tree,
    point: ChainPoint,
}

#[derive(Clone)]
pub struct SettlementIndex {
    checkpoint: Checkpoint,
    history: Tree,
    blocks: Vec<IndexedBlock>,
    txids: BTreeSet<Hash32>,
    spent: BTreeSet<ZcashOutpoint>,
    block_ids: BTreeSet<Hash32>,
}

impl SettlementIndex {
    pub fn new(checkpoint: Checkpoint) -> Self {
        Self {
            checkpoint,
            history: Tree::new(TreeKind::History),
            blocks: Vec::new(),
            txids: BTreeSet::new(),
            spent: BTreeSet::new(),
            block_ids: BTreeSet::from([checkpoint.block_id]),
        }
    }

    pub fn tip(&self) -> ChainPoint {
        self.blocks
            .last()
            .map(|block| block.point)
            .unwrap_or_else(|| ChainPoint {
                height: self.checkpoint.height,
                prefix: self.checkpoint.prefix(),
            })
    }

    pub fn append(&mut self, block: ValidatedBlock) -> Result<(), SettlementError> {
        if self.history.count() == HISTORY_CAPACITY {
            return Err(SettlementError::Capacity);
        }
        let previous = self.tip();
        let previous_id = self
            .blocks
            .last()
            .map(|b| b.block.block_id)
            .unwrap_or(self.checkpoint.block_id);
        if block.network != self.checkpoint.network
            || Some(block.height) != previous.height.checked_add(1)
            || block.previous_block != previous_id
            || self.block_ids.contains(&block.block_id)
        {
            return Err(SettlementError::Chain);
        }
        let mut txids = BTreeSet::new();
        let mut spent = BTreeSet::new();
        let mut events = Vec::new();
        for (index, tx) in block.transactions.iter().enumerate() {
            if tx.height != u64::from(block.height)
                || (tx.expiry_height != 0 && tx.height > tx.expiry_height)
            {
                return Err(SettlementError::Chain);
            }
            if self.txids.contains(&tx.txid)
                || !txids.insert(tx.txid)
                || tx
                    .inputs
                    .iter()
                    .any(|(outpoint, _)| self.spent.contains(outpoint) || !spent.insert(*outpoint))
            {
                return Err(SettlementError::Duplicate);
            }
            let position = u32::try_from(index).map_err(|_| SettlementError::Position)?;
            if let Some(fact) = project_fact(&block, position, tx) {
                if events.len() == EVENT_CAPACITY as usize {
                    return Err(SettlementError::Capacity);
                }
                events.push(fact);
            }
        }
        let mut event_tree = Tree::new(TreeKind::Event);
        for fact in &events {
            event_tree.append(fact_leaf(fact)?)?;
        }
        let entry = BlockEntryV1 {
            network: block.network,
            block_id: block.block_id,
            height: block.height,
            previous_prefix: previous.prefix,
            event_count: event_tree.count(),
            event_root: event_tree.root(),
        };
        self.history.append(block_leaf(&entry)?)?;
        let point = ChainPoint {
            height: block.height,
            prefix: self.history.root(),
        };
        self.txids.extend(txids);
        self.spent.extend(spent);
        self.block_ids.insert(block.block_id);
        self.blocks.push(IndexedBlock {
            block,
            entry,
            events,
            event_tree,
            point,
        });
        Ok(())
    }

    /// Build the replacement before changing the current prefix.
    pub fn replace_suffix(
        &mut self,
        common: ChainPoint,
        suffix: impl IntoIterator<Item = ValidatedBlock>,
    ) -> Result<(), SettlementError> {
        if self.canonical_point(common.height) != Some(common) {
            return Err(SettlementError::Chain);
        }
        let mut replacement = Self::new(self.checkpoint);
        for block in self
            .blocks
            .iter()
            .take((common.height - self.checkpoint.height) as usize)
        {
            replacement.append(block.block.clone())?;
        }
        for block in suffix {
            replacement.append(block)?;
        }
        *self = replacement;
        Ok(())
    }

    pub fn facts_at(&self, height: u32) -> Option<&[EventFactV1]> {
        Some(&self.block(height)?.events)
    }

    fn block(&self, height: u32) -> Option<&IndexedBlock> {
        let index = height.checked_sub(self.checkpoint.height)?.checked_sub(1)?;
        self.blocks.get(index as usize)
    }

    /// Produce the fixed witness slots for an event in the current tip block.
    pub fn witness(
        &self,
        event_rank: u16,
        parents: &[ChainPoint],
    ) -> Result<SettlementWitness, SettlementError> {
        if parents.len() > 2 {
            return Err(SettlementError::Position);
        }
        let current = self.blocks.last().ok_or(SettlementError::Position)?;
        let history_opening = |height: u32| {
            let block = self.block(height).ok_or(SettlementError::Position)?;
            Ok(HistoryOpening {
                entry: block.entry,
                path: self.history.path(height - self.checkpoint.height - 1)?,
            })
        };
        let witness = SettlementWitness {
            current: history_opening(current.entry.height)?,
            parents: parents
                .iter()
                .map(|point| {
                    history_opening(
                        point
                            .height
                            .checked_add(1)
                            .ok_or(SettlementError::Position)?,
                    )
                })
                .collect::<Result<Vec<_>, SettlementError>>()?,
            fact: *current
                .events
                .get(usize::from(event_rank))
                .ok_or(SettlementError::Position)?,
            event: current.event_tree.path(u32::from(event_rank))?,
        };
        witness.verify(self.checkpoint, self.tip(), parents)?;
        Ok(witness)
    }
}

impl CanonicalChain for SettlementIndex {
    fn tip(&self) -> ChainPoint {
        SettlementIndex::tip(self)
    }

    fn checkpoint(&self) -> Checkpoint {
        self.checkpoint
    }

    fn canonical_point(&self, height: u32) -> Option<ChainPoint> {
        if height == self.checkpoint.height {
            return Some(ChainPoint {
                height,
                prefix: self.checkpoint.prefix(),
            });
        }
        Some(self.block(height)?.point)
    }

    fn has_spend_since_checkpoint(&self, outpoint: &ZcashOutpoint) -> bool {
        self.spent.contains(outpoint)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoryOpening {
    pub entry: BlockEntryV1,
    pub path: Path,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettlementWitness {
    pub current: HistoryOpening,
    pub parents: Vec<HistoryOpening>,
    pub fact: EventFactV1,
    pub event: Path,
}

impl SettlementWitness {
    pub fn verify(
        &self,
        checkpoint: Checkpoint,
        tip: ChainPoint,
        parents: &[ChainPoint],
    ) -> Result<(), SettlementError> {
        let count = tip
            .height
            .checked_sub(checkpoint.height)
            .filter(|n| *n != 0)
            .ok_or(SettlementError::Membership)?;
        if self.parents.len() != parents.len()
            || parents.len() > 2
            || self.current.entry.height != tip.height
            || self.fact.network != checkpoint.network
            || self.fact.height != tip.height
            || self.fact.block_id != self.current.entry.block_id
            || self.event.count != self.current.entry.event_count
            || self.event.root(TreeKind::Event, fact_leaf(&self.fact)?)?
                != self.current.entry.event_root
        {
            return Err(SettlementError::Membership);
        }
        let verify_history = |opening: &HistoryOpening| -> Result<(), SettlementError> {
            if opening.entry.network != checkpoint.network
                || opening.path.count != count
                || opening
                    .entry
                    .height
                    .checked_sub(checkpoint.height)
                    .and_then(|h| h.checked_sub(1))
                    != Some(opening.path.index)
                || opening
                    .path
                    .root(TreeKind::History, block_leaf(&opening.entry)?)?
                    != tip.prefix
                || (opening.path.index == 0 && opening.entry.previous_prefix != checkpoint.prefix())
            {
                return Err(SettlementError::Membership);
            }
            Ok(())
        };
        verify_history(&self.current)?;
        for (index, (opening, parent)) in self.parents.iter().zip(parents).enumerate() {
            verify_history(opening)?;
            if parent.height < checkpoint.height
                || parent.height >= tip.height
                || Some(opening.entry.height) != parent.height.checked_add(1)
                || opening.entry.previous_prefix != parent.prefix
                || std::iter::once(&self.current)
                    .chain(&self.parents[..index])
                    .any(|other| other.path.index == opening.path.index && other != opening)
            {
                return Err(SettlementError::Membership);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fc_boundary::{ZcashOutput, ZcashOutputKind};

    fn block(input_count: u32, tx_count: u32) -> ValidatedBlock {
        let checkpoint = super::super::fixtures::CHECKPOINT;
        let height = checkpoint.height + 1;
        let mut transactions = Vec::new();
        for tx in 0..tx_count {
            let mut txid = [1; 32];
            txid[..4].copy_from_slice(&tx.to_le_bytes());
            let mut inputs = Vec::new();
            for vout in 0..input_count {
                inputs.push((ZcashOutpoint { txid, vout }, CoinKind::PqBonsai));
            }
            transactions.push(ZcashV7Tx {
                txid,
                inputs,
                outputs: vec![ZcashOutput {
                    vout: 0,
                    kind: ZcashOutputKind::OpReturn {
                        data: vec![0xfa; 32],
                    },
                }],
                opret: Some([0xfa; 32]),
                expiry_height: 0,
                height: u64::from(height),
            });
        }
        ValidatedBlock {
            network: checkpoint.network,
            height,
            block_id: [2; 32],
            previous_block: checkpoint.block_id,
            transactions,
        }
    }

    #[test]
    fn pcd_v1_capacity_and_eligible_rank() {
        let checkpoint = super::super::fixtures::CHECKPOINT;
        let mut index = SettlementIndex::new(checkpoint);
        assert_eq!(
            index.append(block(1, EVENT_CAPACITY + 1)),
            Err(SettlementError::Capacity)
        );
        assert_eq!(index.tip().height, checkpoint.height);
        index.append(block(1, EVENT_CAPACITY)).unwrap();
        let event = index.witness((EVENT_CAPACITY - 1) as u16, &[]).unwrap();
        assert_eq!(event.event.index, EVENT_CAPACITY - 1);
        assert_eq!(event.event.siblings.len(), EVENT_DEPTH);
        assert_eq!(event.event.count, EVENT_CAPACITY);
        assert!(index.witness(EVENT_CAPACITY as u16, &[]).is_err());

        let leaf = hash_words(HASH_BLOCK, &[]);
        let maximal = Path {
            index: HISTORY_CAPACITY - 1,
            count: HISTORY_CAPACITY,
            siblings: vec![leaf; HISTORY_DEPTH],
        };
        assert!(maximal.root(TreeKind::History, leaf).is_ok());
        let overflowing = Path {
            index: HISTORY_CAPACITY,
            count: HISTORY_CAPACITY + 1,
            ..maximal
        };
        assert!(overflowing.root(TreeKind::History, leaf).is_err());
        let mut at_limit = SettlementIndex::new(Checkpoint {
            height: u32::MAX,
            ..checkpoint
        });
        assert_eq!(at_limit.append(block(1, 1)), Err(SettlementError::Chain));
    }

    #[test]
    fn pcd_v1_eligibility_excludes_invalid_slots_and_ambiguous_anchors() {
        for count in [0, 3] {
            let block = block(count, 1);
            assert_eq!(project_fact(&block, 0, &block.transactions[0]), None);
        }
        let mut block = block(2, 1);
        let tx = &mut block.transactions[0];
        tx.inputs[1] = tx.inputs[0];
        assert_eq!(project_fact(&block, 0, &block.transactions[0]), None);
        let mut block = self::block(1, 1);
        let duplicate = block.transactions[0].outputs[0].clone();
        block.transactions[0].outputs.push(duplicate);
        assert_eq!(project_fact(&block, 0, &block.transactions[0]), None);
    }
}
