//! Typed, in-memory settlement boundary. V1 wire layouts stay in pcd.
//! An approved profile supplies the domain independently of the evidence.
use crate::{pcd::Context, Hash32, ZcashOutpoint};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettlementMode {
    Fce1,
    IronwoodOpret,
    IronwoodMemo,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettlementDomain {
    pub context: Context,
    pub mode: SettlementMode,
    pub ruleset: u16,
    pub checkpoint_height: u32,
    pub checkpoint_block: Hash32,
}

/// Native identifiers are opaque bytes, never reduced to KoalaBear elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IronwoodNullifier(pub Hash32);

/// Ordered resources come from the same monetary transition as the digest.
/// For Mint this list contains the authority even though there is no parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettlementEffect<'a, Token> {
    pub domain: SettlementDomain,
    pub transition: Hash32,
    pub tokens: &'a [Token],
}

pub type OutpointEffect<'a> = SettlementEffect<'a, ZcashOutpoint>;
pub type IronwoodEffect<'a> = SettlementEffect<'a, IronwoodNullifier>;
