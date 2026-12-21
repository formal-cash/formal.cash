//! Restricted Ironwood receipt oracle. Consensus, canonical block selection and
//! the expected transition come from independent callers, never the receipt.
use fc_boundary::{
    settlement::{IronwoodEffect, IronwoodNullifier, SettlementDomain, SettlementMode},
    Hash32,
};
use orchard::keys::{FullViewingKey, Scope, SpendingKey};
use zcash_primitives::transaction::{Transaction, TxVersion};
use zcash_protocol::consensus::BranchId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Position {
    pub height: u32,
    pub block: Hash32,
    pub index: u32,
    pub txid: Hash32,
}

/// Untrusted locator. The verifier fetches the transaction from its own view.
#[derive(Debug, Clone, Copy)]
pub struct Receipt {
    pub position: Position,
    pub action: u32,
    pub parent: Option<Position>,
}

/// A local node must supply both the position and the validated raw transaction.
/// All positions, including a previously verified parent, must use one snapshot.
pub struct Canonical<'a> {
    pub domain: SettlementDomain,
    pub position: Position,
    pub transaction: &'a Transaction,
    pub tip: u32,
}

#[derive(Debug, Clone, Copy)]
pub enum Source {
    Mint {
        authority: IronwoodNullifier,
    },
    Pay {
        parent: Position,
        token: IronwoodNullifier,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Domain,
    Position,
    Source,
    Token,
    Commitment,
}

/// The reader belongs only to the regtest bulletin board.
pub fn test_reader() -> FullViewingKey {
    FullViewingKey::from(&SpendingKey::from_bytes([55; 32]).unwrap())
}

fn read_commitment(tx: &Transaction, mode: SettlementMode) -> Option<Hash32> {
    match mode {
        SettlementMode::IronwoodOpret => {
            let bundle = tx.transparent_bundle()?;
            let [output] = bundle.vout.as_slice() else {
                return None;
            };
            if !bundle.vin.is_empty() || output.value().into_u64() != 0 {
                return None;
            }
            let script = &output.script_pubkey().0 .0;
            script.strip_prefix(&[0x6a, 32])?.try_into().ok()
        }
        SettlementMode::IronwoodMemo if tx.transparent_bundle().is_none() => {
            let reader = test_reader();
            let entries = tx
                .ironwood_bundle()?
                .decrypt_outputs_with_keys(&[reader.to_ivk(Scope::External)]);
            let [(_, _, note, addr, memo)] = entries.as_slice() else {
                return None;
            };
            if *addr != reader.address_at(0u32, Scope::External)
                || note.value().inner() != 0
                || &memo[..5] != b"\xffFCM1"
                || memo[37..].iter().any(|b| *b != 0)
            {
                return None;
            }
            memo[5..37].try_into().ok()
        }
        _ => None,
    }
}

/// The source is derived from approved genesis or the previously checked note.
/// A chain reorg invalidates this result and requires checking the lineage again.
pub fn verify(
    chain: &Canonical<'_>,
    expected: IronwoodEffect<'_>,
    source: Source,
    receipt: Receipt,
) -> Result<(), Error> {
    let tx = chain.transaction;
    if expected.domain != chain.domain
        || chain.domain.ruleset != 2
        || tx.orchard_bundle().is_some()
        || tx.sapling_bundle().is_some()
        || chain.domain.mode == SettlementMode::Fce1
        || tx.version() != TxVersion::V6
        || tx.consensus_branch_id() != BranchId::Nu7
    {
        return Err(Error::Domain);
    }
    let p = chain.position;
    if p != receipt.position
        || p.height > chain.tip
        || p.height <= chain.domain.checkpoint_height
        || tx.txid().as_ref() != &p.txid
    {
        return Err(Error::Position);
    }
    let token = match source {
        Source::Mint { authority } if receipt.parent.is_none() => authority,
        Source::Pay { parent, token }
            if receipt.parent == Some(parent)
                && parent.height < p.height
                && parent.height > chain.domain.checkpoint_height =>
        {
            token
        }
        _ => return Err(Error::Source),
    };
    if expected.tokens != [token] {
        return Err(Error::Token);
    }
    let bundle = tx.ironwood_bundle().ok_or(Error::Token)?;
    let mut indices = bundle
        .actions()
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.nullifier().to_bytes() == token.0).then_some(i));
    if indices.next() != Some(receipt.action as usize) || indices.next().is_some() {
        return Err(Error::Token);
    }
    if read_commitment(tx, chain.domain.mode) != Some(expected.transition) {
        return Err(Error::Commitment);
    }
    Ok(())
}
