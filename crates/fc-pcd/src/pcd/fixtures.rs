//! Shared deterministic block and monetary fixtures for the revision 4 spike.

use fc_boundary::pcd::{
    BackendId, Context, ContinuationEnvelope, Network, NoteClaim, ProofProfile,
};
use fc_boundary::{
    encode_hex, CoinKind, Hash32, MerkleEntry, Seal, ZcashOutpoint, ZcashOutputKind,
};
use fc_csv::{
    AuthProof, Note, Policy, PolicyWitness, SpendAuth, SpendWitness, Transition, TransitionInput,
    WitnessAnchor, ZcashV7Tx,
};

use super::application::{
    monetary_hash, Action, ApplicationError, Delivery, EventBody, Genesis, ProjectedEvent,
    ReferenceLedger, ANCHOR_VERSION,
};
use super::settlement::{CanonicalChain, ChainPoint, Checkpoint, SettlementIndex, ValidatedBlock};

pub const CHECKPOINT: Checkpoint = Checkpoint {
    network: Network::Fixture,
    height: 200,
    block_id: [0x80; 32],
};
pub const CONTEXT: Context = Context {
    network: Network::Fixture,
    genesis: [0xfe; 32],
    asset: [0xfa; 32],
};

pub struct Event {
    pub label: &'static str,
    pub action: Action,
    pub body_height: u32,
    pub inputs: Vec<Delivery>,
    pub outputs: Vec<Delivery>,
    pub parents: Vec<NoteClaim>,
    pub parent_points: Vec<ChainPoint>,
    pub spent: Vec<ZcashOutpoint>,
    pub tip: ChainPoint,
    pub projected: ProjectedEvent,
}

pub struct Fixture {
    pub blocks: Vec<ValidatedBlock>,
    pub events: Vec<Event>,
    pub index: SettlementIndex,
}

impl Fixture {
    pub fn event(&self, label: &str) -> &Event {
        self.events
            .iter()
            .find(|event| event.label == label)
            .expect("registered fixture event")
    }
}

fn identifier(tag: u8, number: u32) -> Hash32 {
    let mut bytes = [tag; 32];
    bytes[..4].copy_from_slice(&number.to_le_bytes());
    bytes
}

fn seal(number: u32) -> Seal {
    Seal {
        outpoint: ZcashOutpoint {
            txid: identifier(0xcd, number),
            vout: 65_537 + number,
        },
        coin_kind: CoinKind::PqBonsai,
        blinding: identifier(0x97, number),
    }
}

fn delivery(number: u32, amount: u64) -> Delivery {
    let opening = seal(number);
    Delivery {
        note: Note {
            asset_id: CONTEXT.asset,
            amount,
            owner_seal: opening.blinded(monetary_hash),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: identifier(0xdc, number),
        },
        opening,
    }
}

pub fn build(reverse_merge: bool) -> Result<Fixture, ApplicationError> {
    let mint = delivery(1, 100);
    let genesis = fork_genesis();
    let authority = genesis.authority;
    let mut ledger = ReferenceLedger::new(genesis);
    let mut fixture = Fixture {
        index: SettlementIndex::new(CHECKPOINT),
        blocks: Vec::new(),
        events: Vec::new(),
    };
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "authority",
        Action::Mint,
        &[],
        &[mint],
        false,
    )?;
    let minted = fixture.event("authority").projected.claims[0];
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "pay",
        Action::Pay,
        &[minted],
        &[delivery(2, 100)],
        false,
    )?;
    append_empty(&mut fixture, false)?;

    let paid = fixture.event("pay").projected.claims[0];
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "split",
        Action::Split,
        &[paid],
        &[delivery(3, 60), delivery(4, 40)],
        false,
    )?;
    let left_seed = fixture.event("split").projected.claims[0];
    let right_seed = fixture.event("split").projected.claims[1];
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "left",
        Action::Pay,
        &[left_seed],
        &[delivery(5, 60)],
        false,
    )?;
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "right-1",
        Action::Pay,
        &[right_seed],
        &[delivery(6, 40)],
        false,
    )?;
    let right_one = fixture.event("right-1").projected.claims[0];
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "right-2",
        Action::Pay,
        &[right_one],
        &[delivery(7, 40)],
        false,
    )?;
    let mut parents = [
        fixture.event("left").projected.claims[0],
        fixture.event("right-2").projected.claims[0],
    ];
    parents.sort_by_key(|parent| parent.output);
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "merge",
        Action::Merge,
        &parents,
        &[delivery(8, 100)],
        reverse_merge,
    )?;
    let merged = fixture.event("merge").projected.claims[0];
    apply(
        &mut fixture,
        &mut ledger,
        &authority,
        "respend",
        Action::Pay,
        &[merged],
        &[delivery(9, 100)],
        reverse_merge,
    )?;
    append_empty(&mut fixture, reverse_merge)?;
    assert_eq!(
        ledger.claims().copied().collect::<Vec<_>>(),
        fixture.event("respend").projected.claims
    );
    assert_eq!(ledger.active_balance(), 100);
    Ok(fixture)
}

/// Build the independent reference ledger for a mint followed by fresh receiver
/// carriers. The amount is workload data, not a payment circuit parameter.
pub fn linear(layers: u32, amount: u64) -> Result<(Genesis, Fixture), ApplicationError> {
    if !(1..=64).contains(&layers) || amount == 0 {
        return Err(ApplicationError::Layout);
    }
    linear_with_deliveries(
        (1..=layers + 1).map(|i| delivery(i, amount)).collect(),
        seal(0),
        amount,
    )
}

pub fn linear_with_deliveries(
    deliveries: Vec<Delivery>,
    authority: Seal,
    amount: u64,
) -> Result<(Genesis, Fixture), ApplicationError> {
    if !(2..=65).contains(&deliveries.len()) || amount == 0 {
        return Err(ApplicationError::Layout);
    }
    let mut deliveries = deliveries.into_iter();
    let mint = deliveries.next().ok_or(ApplicationError::Layout)?;
    let genesis = Genesis {
        context: CONTEXT,
        cap: amount,
        authority,
        initial_note: mint.note.commitment(monetary_hash),
    };
    let mut ledger = ReferenceLedger::new(genesis.clone());
    let mut fixture = Fixture {
        index: SettlementIndex::new(CHECKPOINT),
        blocks: Vec::new(),
        events: Vec::new(),
    };
    apply(
        &mut fixture,
        &mut ledger,
        &genesis.authority,
        "authority",
        Action::Mint,
        &[],
        &[mint],
        false,
    )?;
    for recipient in deliveries {
        let parent = fixture
            .events
            .last()
            .expect("mint already applied")
            .projected
            .claims[0];
        apply(
            &mut fixture,
            &mut ledger,
            &genesis.authority,
            "pay",
            Action::Pay,
            &[parent],
            &[recipient],
            false,
        )?;
        assert_eq!(ledger.active_balance(), u128::from(amount));
        assert_eq!(ledger.claims().count(), 1);
    }
    Ok((genesis, fixture))
}

pub(crate) fn fork_genesis() -> Genesis {
    Genesis {
        context: CONTEXT,
        cap: 100,
        authority: seal(0),
        initial_note: delivery(1, 100).note.commitment(monetary_hash),
    }
}

fn next_block(fixture: &Fixture, alternate: bool) -> ValidatedBlock {
    let height = fixture.index.tip().height + 1;
    ValidatedBlock {
        network: CONTEXT.network,
        height,
        block_id: identifier(if alternate { 0xcb } else { 0xca }, height),
        previous_block: fixture
            .blocks
            .last()
            .map(|block| block.block_id)
            .unwrap_or(CHECKPOINT.block_id),
        transactions: Vec::new(),
    }
}

fn append_empty(fixture: &mut Fixture, alternate: bool) -> Result<(), ApplicationError> {
    let block = next_block(fixture, alternate);
    fixture.index.append(block.clone())?;
    fixture.blocks.push(block);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn apply(
    fixture: &mut Fixture,
    ledger: &mut ReferenceLedger,
    authority: &Seal,
    label: &'static str,
    action: Action,
    parents: &[NoteClaim],
    outputs: &[Delivery],
    alternate: bool,
) -> Result<(), ApplicationError> {
    let mut block = next_block(fixture, alternate);
    // Every block containing a monetary event has an ordinary preceding transaction.
    // Its outpoint remains visible to the full spentness view.
    block.transactions.push(ZcashV7Tx {
        txid: identifier(0xdd, block.height),
        inputs: vec![(
            ZcashOutpoint {
                txid: identifier(0x88, block.height),
                vout: 900,
            },
            CoinKind::LegacyEcdsa,
        )],
        outputs: vec![],
        opret: None,
        expiry_height: 0,
        height: u64::from(block.height),
    });
    let mut inputs = Vec::with_capacity(parents.len());
    let mut input_deliveries = Vec::with_capacity(parents.len());
    for parent in parents {
        let delivery = ledger
            .delivery(parent.output)
            .ok_or(ApplicationError::Parent)?;
        input_deliveries.push(delivery.clone());
        let outpoint = delivery.opening.outpoint;
        inputs.push(TransitionInput {
            note: delivery.note.clone(),
            witness: SpendWitness {
                seal_opening: delivery.opening,
                auth_proof: AuthProof::BonsaiCarrierWitness {
                    txid: outpoint.txid,
                    vout: outpoint.vout,
                },
                policy_witness: PolicyWitness::None,
            },
        });
    }
    let spent = if action == Action::Mint {
        vec![authority.outpoint]
    } else {
        inputs
            .iter()
            .map(|input| input.witness.seal_opening.outpoint)
            .collect()
    };
    let body = EventBody {
        action,
        body_height: block.height - 1,
        parents,
        outputs,
        spent: &spent,
    };
    let transition = (action != Action::Mint).then(|| Transition {
        inputs,
        outputs: outputs
            .iter()
            .map(|delivery| delivery.note.clone())
            .collect(),
        burn_amount: 0,
        block_height: u64::from(body.body_height),
    });
    let mut wire_inputs = spent
        .iter()
        .map(|&outpoint| (outpoint, CoinKind::PqBonsai))
        .collect::<Vec<_>>();
    if action == Action::Merge && alternate {
        wire_inputs.reverse();
    }
    wire_inputs.insert(
        0,
        (
            ZcashOutpoint {
                txid: identifier(0xa8, block.height),
                vout: 33,
            },
            CoinKind::LegacyEcdsa,
        ),
    );
    let anchor = WitnessAnchor::build(
        identifier(if alternate { 0x42 } else { 0xcc }, block.height),
        wire_inputs,
        vec![],
        vec![MerkleEntry {
            asset_id: CONTEXT.asset,
            tx_digest: body.digest(CONTEXT)?,
        }],
        ANCHOR_VERSION,
        0,
        u64::from(block.height),
        monetary_hash,
    )
    .map_err(ApplicationError::Transition)?;
    block.transactions.push(anchor.zcash_tx.clone());
    fixture.index.append(block.clone())?;
    fixture.blocks.push(block);
    let tip = fixture.index.tip();
    let block_height = body.body_height;
    let projected = ledger.apply(&fixture.index, 0, body, transition.as_ref(), &anchor)?;
    let parent_points = parents
        .iter()
        .map(|note| ChainPoint {
            height: note.height,
            prefix: note.prefix,
        })
        .collect();
    fixture.events.push(Event {
        label,
        action,
        body_height: block_height,
        inputs: input_deliveries,
        outputs: outputs.to_vec(),
        parents: parents.to_vec(),
        parent_points,
        spent,
        tip,
        projected,
    });
    Ok(())
}

/// Public block effects used as input by the independent Lean projection.
/// The line grammar uses one space between fields and a dash for an empty list.
pub fn render_blocks(fixture: &Fixture) -> String {
    use std::fmt::Write;
    let mut out = format!(
        "checkpoint {} {} {}\n",
        CHECKPOINT.network as u8,
        CHECKPOINT.height,
        encode_hex(&CHECKPOINT.block_id)
    );
    for block in &fixture.blocks {
        writeln!(
            out,
            "block {} {} {}",
            block.height,
            encode_hex(&block.block_id),
            encode_hex(&block.previous_block)
        )
        .unwrap();
        for tx in &block.transactions {
            let inputs = tx
                .inputs
                .iter()
                .map(|(outpoint, kind)| {
                    format!(
                        "{}:{}:{}",
                        encode_hex(&outpoint.txid),
                        outpoint.vout,
                        kind.to_tag()
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            let oprets = tx
                .outputs
                .iter()
                .filter_map(|out| match &out.kind {
                    ZcashOutputKind::OpReturn { data } => Some(encode_hex(data)),
                    _ => None,
                })
                .collect::<Vec<_>>()
                .join(",");
            writeln!(
                out,
                "tx {} {} {}",
                encode_hex(&tx.txid),
                nonempty(&inputs),
                nonempty(&oprets)
            )
            .unwrap();
        }
    }
    out
}

fn nonempty(text: &str) -> &str {
    if text.is_empty() {
        "-"
    } else {
        text
    }
}

pub fn render_projection(fixture: &Fixture) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for block in &fixture.blocks {
        let point = fixture.index.canonical_point(block.height).unwrap();
        let root = fc_boundary::pack_koala_root(&point.prefix).unwrap();
        let facts = fixture.index.facts_at(block.height).unwrap();
        writeln!(
            out,
            "prefix {} {} {}",
            block.height,
            facts.len(),
            encode_hex(&root)
        )
        .unwrap();
        for (rank, fact) in facts.iter().enumerate() {
            writeln!(
                out,
                "fact {} {} {}",
                block.height,
                rank,
                encode_hex(&fact.encode().unwrap())
            )
            .unwrap();
        }
    }
    out
}

pub fn render_claims(fixture: &Fixture) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for event in &fixture.events {
        let projected = &event.projected;
        let slots = projected
            .wire_slots
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            out,
            "event {} {} {}",
            event.label,
            encode_hex(&projected.transition_digest),
            slots
        )
        .unwrap();
        if let Some(pair) = projected.pair {
            writeln!(out, "pair {}", encode_hex(&pair.encode().unwrap())).unwrap();
        }
        for claim in &projected.claims {
            writeln!(
                out,
                "claim {} {}",
                event.label,
                encode_hex(&claim.encode().unwrap())
            )
            .unwrap();
        }
    }
    out
}

/// A codec-only vector with opaque proof and encrypted-delivery bytes.
pub fn render_envelope(fixture: &Fixture) -> String {
    let profile = ProofProfile {
        backend: BackendId::Fri,
        profile_id: [2; 32],
        max_layer: Some(64),
        max_proof: 32,
        max_delivery: 32,
    };
    let envelope = ContinuationEnvelope {
        claim: fixture.event("authority").projected.claims[0],
        layer: Some(0),
        proof: &[1, 2],
        encrypted_delivery: &[3, 4],
    };
    format!(
        "{}\n",
        encode_hex(&envelope.encode(&profile).expect("canonical codec fixture"))
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcd::settlement::SettlementError;
    use fc_boundary::pcd::{CodecError, EventFactV1};

    #[test]
    fn pcd_v1_golden_corpus_matches_fixture_runner() {
        for (reverse, blocks, projection, claims) in [
            (
                false,
                include_str!("../../../../fixtures/pcd/v1/forward.blocks"),
                include_str!("../../../../fixtures/pcd/v1/forward.projection"),
                include_str!("../../../../fixtures/pcd/v1/forward.claims"),
            ),
            (
                true,
                include_str!("../../../../fixtures/pcd/v1/reverse.blocks"),
                include_str!("../../../../fixtures/pcd/v1/reverse.projection"),
                include_str!("../../../../fixtures/pcd/v1/reverse.claims"),
            ),
        ] {
            let fixture = build(reverse).unwrap();
            assert_eq!(render_blocks(&fixture), blocks);
            assert_eq!(render_projection(&fixture), projection);
            assert_eq!(render_claims(&fixture), claims);
            assert_eq!(fixture.index.facts_at(203), Some(&[][..]));
            let split = &fixture.event("split").projected.claims;
            assert_eq!(split[0].output.event_id, split[1].output.event_id);
            assert_ne!(split[0].output, split[1].output);
            let merge = &fixture.event("merge").projected;
            assert_eq!(merge.wire_slots, if reverse { [1, 0] } else { [0, 1] });
            assert!(merge.settlement.parents.contains(&merge.settlement.current));
            for event in fixture.events {
                let fact = event.projected.settlement.fact;
                assert_eq!(EventFactV1::decode(&fact.encode().unwrap()), Ok(fact));
                for claim in event.projected.claims {
                    assert_eq!(NoteClaim::decode(&claim.encode().unwrap()), Ok(claim));
                }
            }
        }
    }

    #[test]
    fn pcd_v1_reorg_and_unindexed_spends() {
        let mut forward = build(false).unwrap();
        let reverse = build(true).unwrap();
        let common = forward.index.canonical_point(207).unwrap();
        let old_merge = forward.event("merge").tip;
        let old_tip = forward.index.tip();
        assert_eq!(
            forward.index.canonical_point(old_merge.height),
            Some(old_merge)
        );
        let ordinary = forward.blocks[0].transactions[0].inputs[0].0;
        assert!(forward.index.has_spend_since_checkpoint(&ordinary));
        assert!(forward
            .index
            .facts_at(201)
            .unwrap()
            .iter()
            .all(|fact| fact.tx_position != 0));

        let mut bad = reverse.blocks[7..].to_vec();
        bad[0].previous_block = [0; 32];
        assert_eq!(
            forward.index.replace_suffix(common, bad),
            Err(SettlementError::Chain)
        );
        assert_eq!(forward.index.tip(), old_tip);
        forward
            .index
            .replace_suffix(common, reverse.blocks[7..].iter().cloned())
            .unwrap();
        assert_eq!(forward.index.tip(), reverse.index.tip());
        assert_eq!(forward.index.canonical_point(207), Some(common));
        assert_ne!(forward.index.canonical_point(208), Some(old_merge));
        let merge = forward.event("merge");
        assert!(merge
            .projected
            .settlement
            .verify(CHECKPOINT, reverse.event("merge").tip, &merge.parent_points)
            .is_err());
        let mut altered = reverse.event("merge").projected.settlement.clone();
        altered.parents[0].path.index ^= 1;
        assert!(altered
            .verify(
                CHECKPOINT,
                reverse.event("merge").tip,
                &reverse.event("merge").parent_points
            )
            .is_err());
    }

    #[test]
    fn pcd_v1_decoders_reject_noncanonical_and_context_mismatches() {
        let fixture = build(false).unwrap();
        let mint = &fixture.event("authority").projected;
        let mut fact = mint.settlement.fact.encode().unwrap();
        fact[147] = 1;
        assert_eq!(EventFactV1::decode(&fact), Err(CodecError::Value));
        let mut fact = fixture
            .event("merge")
            .projected
            .settlement
            .fact
            .encode()
            .unwrap();
        let first = fact[110..147].to_vec();
        fact[147..184].copy_from_slice(&first);
        assert_eq!(EventFactV1::decode(&fact), Err(CodecError::Value));
        let mut claim = mint.claims[0].encode().unwrap();
        claim[167] = 0xff; // High byte of the last canonical prefix limb at offset 167.
        assert_eq!(NoteClaim::decode(&claim), Err(CodecError::Value));

        let profile = ProofProfile {
            backend: BackendId::Fri,
            profile_id: [2; 32],
            max_layer: Some(64),
            max_proof: 32,
            max_delivery: 32,
        };
        let envelope = ContinuationEnvelope {
            claim: mint.claims[0],
            layer: Some(0),
            proof: &[1, 2],
            encrypted_delivery: &[3, 4],
        };
        let bytes = envelope.encode(&profile).unwrap();
        assert_eq!(
            render_envelope(&fixture),
            include_str!("../../../../fixtures/pcd/v1/continuation.hex")
        );
        assert_eq!(ContinuationEnvelope::decode(&bytes, &profile), Ok(envelope));
        let whir = ProofProfile {
            backend: BackendId::Whir,
            ..profile
        };
        assert_eq!(
            ContinuationEnvelope::decode(&bytes, &whir),
            Err(CodecError::Context)
        );
        let mut wrong_purpose = bytes.clone();
        wrong_purpose[4] = 2;
        assert_eq!(
            ContinuationEnvelope::decode(&wrong_purpose, &profile),
            Err(CodecError::Tag)
        );
        let mut oversized = bytes.clone();
        oversized[219..223].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            ContinuationEnvelope::decode(&oversized, &profile),
            Err(CodecError::Length)
        );
        let mut trailing = bytes;
        trailing.push(0);
        assert_eq!(
            ContinuationEnvelope::decode(&trailing, &profile),
            Err(CodecError::Length)
        );
        let pair = fixture
            .event("merge")
            .projected
            .pair
            .unwrap()
            .encode()
            .unwrap();
        assert_eq!(
            ContinuationEnvelope::decode(&pair, &profile),
            Err(CodecError::Tag)
        );
    }
}
