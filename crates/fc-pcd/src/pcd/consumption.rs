//! Settlement-only checks against a caller-selected chain. No wire format or wallet
//! dispatch here. The monetary relation must supply the digest and ordered resources
//! from the same transition, including the mint authority for a zero-parent mint.
use super::application::{carrier_slots, monetary_hash, ApplicationError, ANCHOR_VERSION};
use super::settlement::{CanonicalChain, ChainPoint, SettlementWitness};
use fc_boundary::{
    pcd::RULESET,
    settlement::{SettlementDomain, SettlementEffect, SettlementMode},
    ZcashOutpoint,
};
use fc_csv::WitnessAnchor;

pub struct ExpectedConsumption<'a, Token> {
    pub effect: SettlementEffect<'a, Token>,
    pub parents: &'a [ChainPoint],
    pub inclusion: ChainPoint,
}

/// Separate from PcdBackend. Associated types prevent passing one mode's
/// resources or evidence to a different mode's verification procedure.
pub trait SettlementAdapter {
    type Token;
    type Evidence<'a>;
    type View: ?Sized;
    type Mapping;

    fn verify_consumption(
        &self,
        expected: &ExpectedConsumption<'_, Self::Token>,
        evidence: Self::Evidence<'_>,
        chain: &Self::View,
    ) -> Result<Self::Mapping, ApplicationError>;
}

pub struct Fce1 {
    /// Resolved from the approved asset, independently of the proof.
    pub domain: SettlementDomain,
}

pub struct Fce1Evidence<'a> {
    pub paths: &'a SettlementWitness,
    pub anchor: &'a WitnessAnchor,
}

impl SettlementAdapter for Fce1 {
    type Token = ZcashOutpoint;
    type Evidence<'a> = Fce1Evidence<'a>;
    type View = dyn CanonicalChain;
    type Mapping = Vec<u8>;

    fn verify_consumption(
        &self,
        expected: &ExpectedConsumption<'_, Self::Token>,
        Fce1Evidence { paths, anchor }: Self::Evidence<'_>,
        chain: &Self::View,
    ) -> Result<Self::Mapping, ApplicationError> {
        let checkpoint = chain.checkpoint();
        if self.domain != expected.effect.domain
            || self.domain.mode != SettlementMode::Fce1
            || self.domain.ruleset != RULESET
            || checkpoint.network != self.domain.context.network
            || checkpoint.height != self.domain.checkpoint_height
            || checkpoint.block_id != self.domain.checkpoint_block
            || expected.effect.tokens.len() != expected.parents.len().max(1)
            || chain.canonical_point(expected.inclusion.height) != Some(expected.inclusion)
        {
            return Err(ApplicationError::Anchor);
        }
        paths.verify(checkpoint, expected.inclusion, expected.parents)?;
        let fact = &paths.fact;
        if super::settlement::project_transaction(
            fact.network,
            fact.block_id,
            fact.height,
            fact.tx_position,
            &anchor.zcash_tx,
        )
        .as_ref()
            != Some(fact)
            || anchor.zcash_tx.height != u64::from(fact.height)
            || anchor.zcash_tx.opret != Some(fact.unique_opret)
            || anchor.opret_version != ANCHOR_VERSION
        {
            return Err(ApplicationError::Anchor);
        }
        anchor
            .verify_anchors(
                &self.domain.context.asset,
                &expected.effect.transition,
                monetary_hash,
            )
            .map_err(ApplicationError::Transition)?;
        carrier_slots(fact, expected.effect.tokens)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcd::fixtures::{build, CONTEXT};
    use fc_boundary::MerkleEntry;

    #[test]
    fn fce1_matches_reference_ledger_in_both_orders() {
        for reverse in [false, true] {
            let fixture = build(reverse).unwrap();
            let checkpoint = fixture.index.checkpoint();
            let domain = SettlementDomain {
                context: CONTEXT,
                mode: SettlementMode::Fce1,
                ruleset: RULESET,
                checkpoint_height: checkpoint.height,
                checkpoint_block: checkpoint.block_id,
            };
            let adapter = Fce1 { domain };
            for event in &fixture.events {
                let projected = &event.projected;
                let fact = &projected.settlement.fact;
                let block = fixture
                    .blocks
                    .iter()
                    .find(|b| b.height == fact.height)
                    .unwrap();
                let anchor = WitnessAnchor {
                    zcash_tx: block.transactions[fact.tx_position as usize].clone(),
                    entries: vec![MerkleEntry {
                        asset_id: CONTEXT.asset,
                        tx_digest: projected.transition_digest,
                    }],
                    opret_version: ANCHOR_VERSION,
                };

                let mut expected = ExpectedConsumption {
                    effect: SettlementEffect {
                        domain,
                        transition: projected.transition_digest,
                        tokens: &event.spent,
                    },
                    parents: &event.parent_points,
                    inclusion: event.tip,
                };
                let check = |claim: &ExpectedConsumption<'_, ZcashOutpoint>| {
                    adapter.verify_consumption(
                        claim,
                        Fce1Evidence {
                            paths: &projected.settlement,
                            anchor: &anchor,
                        },
                        &fixture.index,
                    )
                };
                assert_eq!(check(&expected).unwrap(), projected.wire_slots);
                let mut invalid_anchor = anchor.clone();
                invalid_anchor.zcash_tx.inputs.last_mut().unwrap().0.vout ^= 1;
                assert!(adapter
                    .verify_consumption(
                        &expected,
                        Fce1Evidence {
                            paths: &projected.settlement,
                            anchor: &invalid_anchor
                        },
                        &fixture.index
                    )
                    .is_err());
                let mut wrong = projected.settlement.clone();
                wrong.fact.consumed.swap(0, 1);
                assert!(adapter
                    .verify_consumption(
                        &expected,
                        Fce1Evidence {
                            paths: &wrong,
                            anchor: &anchor
                        },
                        &fixture.index
                    )
                    .is_err());
                expected.effect.domain.mode = SettlementMode::IronwoodMemo;
                assert!(check(&expected).is_err());
                expected.effect.domain = domain;
                expected.inclusion.prefix.limbs[0] ^= 1;
                assert!(check(&expected).is_err());
                expected.inclusion = event.tip;
                expected.effect.transition[0] ^= 1;
                assert!(check(&expected).is_err());
                expected.effect.transition = projected.transition_digest;
                expected.effect.domain.context.genesis[0] ^= 1;
                assert!(check(&expected).is_err());
                expected.effect.domain.context = CONTEXT;
                expected.inclusion.height += 1;
                assert!(check(&expected).is_err());
                expected.inclusion = event.tip;
                let repeated = [event.spent[0]; 2];
                expected.effect.tokens = &repeated;
                assert!(check(&expected).is_err());
            }
        }
    }
}
