use std::fs;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::Path;

use fc_boundary::pcd::{NoteClaim, OutputId};
use fc_boundary::{
    eval_hash_call, CoinKind, Hash32, HashCall, Seal, ZcashOutpoint, ZcashOutput, ZcashOutputKind,
};
use fc_csv::{Note, Policy, SpendAuth, ZcashV7Tx};
use fc_pcd::pcd::{
    application::{
        carrier_slots, event_id, monetary_hash, Action, Delivery, EventBody, Genesis,
        ProjectedEvent, ANCHOR_VERSION,
    },
    backend::fri::{prove_fixture_event, prove_fixture_split, FixtureProof},
    fixtures::{self, Event, CHECKPOINT, CONTEXT},
    settlement::{CanonicalChain, ChainPoint, SettlementIndex, ValidatedBlock},
};
use serde::{Deserialize, Serialize};

use super::storage::{load, nonce, pack, read, unpack, write};
use crate::backup::{sha3_256, XWingKem};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Opening {
    pub amount: u64,
    pub funding: Hash32,
    pub vout: u32,
    pub blinding: Hash32,
    pub nonce: Hash32,
}

impl Opening {
    pub fn delivery(&self) -> Delivery {
        let opening = Seal {
            outpoint: self.outpoint(),
            coin_kind: CoinKind::PqBonsai,
            blinding: self.blinding,
        };
        Delivery {
            note: Note {
                asset_id: CONTEXT.asset,
                amount: self.amount,
                owner_seal: opening.blinded(monetary_hash),
                spend_auth: SpendAuth::BonsaiCarrier,
                policy: Policy::Unconditional,
                nonce: self.nonce,
            },
            opening,
        }
    }

    fn new(amount: u64, funding: Hash32) -> Result<Self, String> {
        Ok(Self {
            amount,
            funding,
            vout: 0,
            blinding: nonce()?,
            nonce: nonce()?,
        })
    }

    pub fn outpoint(&self) -> ZcashOutpoint {
        ZcashOutpoint {
            txid: self.funding,
            vout: self.vout,
        }
    }
}

#[derive(Serialize, Deserialize)]
pub(super) struct Keys {
    pub version: u8,
    pub ordinal: Option<u16>,
    pub backup: Hash32,
    pub inbox: Hash32,
    carrier: Hash32,
}

impl Keys {
    fn new(ordinal: Option<u16>) -> Result<Self, String> {
        Ok(Self {
            version: 1,
            ordinal,
            backup: nonce()?,
            inbox: nonce()?,
            carrier: nonce()?,
        })
    }

    pub fn funding(&self) -> Hash32 {
        sha3_256(&[b"fc-pcd-fixture-carrier-v1".as_slice(), &self.carrier].concat())
    }

    pub fn load(dir: &Path) -> Result<Self, String> {
        let value: Self = load(&dir.join("keys"))?;
        if value.version != 1 {
            return Err("unsupported wallet key version".into());
        }
        Ok(value)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Invoice {
    pub opening: Opening,
    pub txid: Hash32,
}
#[derive(Serialize, Deserialize)]
pub(super) struct Hop {
    claim: Vec<u8>,
    pub transition: Hash32,
    pub txid: Hash32,
    pub funding: Hash32,
    pub inbox: Vec<u8>,
    pub verifier_digest: Hash32,
}

impl Hop {
    pub fn claim(&self) -> Result<NoteClaim, String> {
        NoteClaim::decode(&self.claim).map_err(|e| format!("{e:?}"))
    }
}

#[derive(Serialize, Deserialize)]
struct Effect {
    txid: Hash32,
    inputs: Vec<(Hash32, u32, bool)>,
    opret: Option<Hash32>,
}

#[derive(Serialize, Deserialize)]
struct Block {
    height: u32,
    id: Hash32,
    previous: Hash32,
    effects: Vec<Effect>,
}

impl Block {
    fn validated(&self) -> ValidatedBlock {
        let transactions = self
            .effects
            .iter()
            .map(|effect| ZcashV7Tx {
                txid: effect.txid,
                inputs: effect
                    .inputs
                    .iter()
                    .map(|&(txid, vout, pq)| {
                        (
                            ZcashOutpoint { txid, vout },
                            if pq {
                                CoinKind::PqBonsai
                            } else {
                                CoinKind::LegacyEcdsa
                            },
                        )
                    })
                    .collect(),
                opret: effect.opret,
                outputs: effect
                    .opret
                    .map(|data| ZcashOutput {
                        vout: 0,
                        kind: ZcashOutputKind::OpReturn {
                            data: data.to_vec(),
                        },
                    })
                    .into_iter()
                    .collect(),
                expiry_height: 0,
                height: u64::from(self.height),
            })
            .collect();
        ValidatedBlock {
            network: CONTEXT.network,
            height: self.height,
            block_id: self.id,
            previous_block: self.previous,
            transactions,
        }
    }
}

#[derive(Serialize, Deserialize)]
pub(super) struct Profile {
    version: u8,
    pub amount: u64,
    authority: Hash32,
    initial_note: Hash32,
    hops: Vec<Hop>,
    blocks: Vec<Block>,
    #[serde(skip)]
    pub fork: Option<ForkRoute>,
}

#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) struct ForkRoute {
    pub parent: u16,
}

impl ForkRoute {
    const LEFT: [u16; 5] = [1, 3, 5, 7, 9];
    const RIGHT: [u16; 8] = [2, 4, 6, 8, 10, 11, 12, 13];
    const LAST: u16 = 13;

    pub fn outputs(self) -> [u16; 2] {
        [self.parent + 1, self.parent + 2]
    }

    fn successor(self, ordinal: u16) -> Option<u16> {
        [Self::LEFT.as_slice(), Self::RIGHT.as_slice()]
            .into_iter()
            .flat_map(|branch| branch.windows(2))
            .find_map(|edge| (self.parent + edge[0] == ordinal).then_some(self.parent + edge[1]))
    }
}

impl Profile {
    pub fn load(dir: &Path) -> Result<Self, String> {
        let bytes = read(&dir.join("fixture.profile"))?;
        match bytes.first() {
            Some(1) => {
                let value: Self = unpack(&bytes)?;
                if !(2..=65).contains(&value.hops.len()) || value.blocks.len() != value.hops.len() {
                    return Err("invalid linear fixture profile".into());
                }
                Ok(value)
            }
            Some(2) => {
                let (mut value, route): (Self, ForkRoute) = unpack(&bytes)?;
                if !(1..=64).contains(&route.parent)
                    || value.hops.len() != usize::from(route.parent + ForkRoute::LAST + 1)
                    || value.blocks.len() + 1 != value.hops.len()
                {
                    return Err("invalid fork fixture profile".into());
                }
                value.fork = Some(route);
                Ok(value)
            }
            _ => Err("unsupported fixture profile".into()),
        }
    }

    pub fn next_payment(&self, ordinal: Option<u16>) -> Result<u16, String> {
        let next = match (ordinal, self.fork) {
            (None, _) => Some(0),
            (Some(i), Some(route)) if i >= route.parent => route.successor(i),
            (Some(i), _) => i.checked_add(1),
        };
        next.filter(|i| usize::from(*i) < self.hops.len())
            .ok_or_else(|| "no approved one-output payment for this wallet".into())
    }

    pub fn split_outputs(&self, parent: u16) -> Result<[u16; 2], String> {
        self.fork
            .filter(|route| route.parent == parent)
            .map(ForkRoute::outputs)
            .ok_or_else(|| "no approved Split for this wallet".into())
    }

    pub fn output_slot(&self, ordinal: u16) -> u8 {
        u8::from(self.fork.is_some_and(|route| ordinal == route.outputs()[1]))
    }

    pub fn genesis(&self) -> Genesis {
        Genesis {
            context: CONTEXT,
            cap: self.amount,
            initial_note: self.initial_note,
            authority: Seal {
                outpoint: ZcashOutpoint {
                    txid: self.authority,
                    vout: 0,
                },
                coin_kind: CoinKind::PqBonsai,
                blinding: [0; 32],
            },
        }
    }

    pub fn hop(&self, ordinal: u16) -> Result<&Hop, String> {
        self.hops
            .get(usize::from(ordinal))
            .ok_or_else(|| "fixture ordinal outside profile".into())
    }

    pub fn chain(&self, height: u32) -> Result<SettlementIndex, String> {
        let count = height
            .checked_sub(CHECKPOINT.height)
            .ok_or("tip predates checkpoint")? as usize;
        if count > self.blocks.len() {
            return Err("tip exceeds fixture feed".into());
        }
        let mut index = SettlementIndex::new(CHECKPOINT);
        for block in &self.blocks[..count] {
            index
                .append(block.validated())
                .map_err(|e| format!("fixture chain: {e:?}"))?;
        }
        Ok(index)
    }
}

pub fn provision(root: &Path, layers: u16) -> Result<(), String> {
    if !(1..=64).contains(&layers) {
        return Err("expected 1–64 fixture payments".into());
    }
    let make_dir = |path: &Path| {
        fs::DirBuilder::new()
            .mode(0o700)
            .create(path)
            .map_err(|e| e.to_string())
    };
    make_dir(root)?;
    let public = root.join("public");
    make_dir(&public)?;
    let mint = Keys::new(None)?;
    let keys = (0..=layers)
        .map(|i| Keys::new(Some(i)))
        .collect::<Result<Vec<_>, _>>()?;
    let openings = keys
        .iter()
        .map(|key| Opening::new(100, key.funding()))
        .collect::<Result<Vec<_>, _>>()?;
    let authority = Seal {
        outpoint: ZcashOutpoint {
            txid: mint.funding(),
            vout: 0,
        },
        coin_kind: CoinKind::PqBonsai,
        blinding: [0; 32],
    };
    let (genesis, fixture) = fixtures::linear_with_deliveries(
        openings.iter().map(Opening::delivery).collect(),
        authority,
        100,
    )
    .map_err(|e| format!("{e:?}"))?;

    let mut hops = Vec::new();
    let mut parent: Option<fc_pcd::pcd::backend::fri::FixtureProof> = None;
    for (i, event) in fixture.events.iter().enumerate() {
        let current = prove_fixture_event(
            &genesis,
            event,
            parent
                .as_ref()
                .map(|p| (p.verifier.as_slice(), p.proof.as_slice())),
        )?;
        let txid = event.projected.settlement.fact.txid;
        let name = if i == 0 {
            "mint".to_owned()
        } else {
            format!("w{:03}", i - 1)
        };
        let dir = root.join(name);
        make_dir(&dir)?;
        let source = if i == 0 { &mint } else { &keys[i - 1] };
        write(&dir.join("keys"), &pack(source)?)?;
        write(
            &dir.join("invoice"),
            &pack(&Invoice {
                opening: openings[i].clone(),
                txid,
            })?,
        )?;
        let verifier_digest = sha3_256(&current.verifier);
        let verifier = public.join(format!("v{i:03}"));
        write(&verifier, &current.verifier)?;
        fs::set_permissions(verifier, fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        hops.push(Hop {
            claim: event.projected.claims[0]
                .encode()
                .map_err(|e| format!("{e:?}"))?
                .to_vec(),
            transition: event.projected.transition_digest,
            txid,
            funding: keys[i].funding(),
            inbox: XWingKem::keygen_from_seed(&keys[i].inbox),
            verifier_digest,
        });
        parent = Some(current);
    }
    let final_dir = root.join(format!("w{layers:03}"));
    make_dir(&final_dir)?;
    write(&final_dir.join("keys"), &pack(&keys[usize::from(layers)])?)?;
    let blocks = fixture
        .blocks
        .iter()
        .map(|block| Block {
            height: block.height,
            id: block.block_id,
            previous: block.previous_block,
            effects: block
                .transactions
                .iter()
                .map(|tx| Effect {
                    txid: tx.txid,
                    opret: tx.opret,
                    inputs: tx
                        .inputs
                        .iter()
                        .map(|(outpoint, kind)| {
                            (outpoint.txid, outpoint.vout, *kind == CoinKind::PqBonsai)
                        })
                        .collect(),
                })
                .collect(),
        })
        .collect();
    let path = public.join("fixture.profile");
    write(
        &path,
        &pack(&Profile {
            version: 1,
            amount: genesis.cap,
            authority: authority.outpoint.txid,
            initial_note: genesis.initial_note,
            hops,
            blocks,
            fork: None,
        })?,
    )?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    Ok(())
}

fn append_branch_event(
    profile: &mut Profile,
    chain: &mut SettlementIndex,
    action: Action,
    parent: NoteClaim,
    input: &Opening,
    outputs: &[Opening],
) -> Result<Event, String> {
    let body_height = chain.tip().height;
    let parents = [parent];
    let spent = [input.outpoint()];
    let outputs: Vec<_> = outputs.iter().map(Opening::delivery).collect();
    let transition = EventBody {
        action,
        body_height,
        parents: &parents,
        outputs: &outputs,
        spent: &spent,
    }
    .digest(CONTEXT)
    .map_err(|e| format!("{e:?}"))?;
    if chain.has_spend_since_checkpoint(&spent[0]) {
        return Err("branch fixture parent is already spent".into());
    }
    let txid = nonce()?;
    let leaf = eval_hash_call(
        &HashCall::MerkleLeaf {
            asset_id: CONTEXT.asset,
            tx_digest: transition,
        },
        monetary_hash,
    );
    let anchor = eval_hash_call(
        &HashCall::Opret {
            version: ANCHOR_VERSION,
            merkle_root: leaf,
        },
        monetary_hash,
    );
    let block = Block {
        height: body_height
            .checked_add(1)
            .ok_or("fixture height overflow")?,
        id: nonce()?,
        previous: profile.blocks.last().ok_or("missing fixture block")?.id,
        effects: vec![Effect {
            txid,
            inputs: vec![(spent[0].txid, spent[0].vout, true)],
            opret: Some(anchor),
        }],
    };
    chain
        .append(block.validated())
        .map_err(|e| format!("{e:?}"))?;
    profile.blocks.push(block);
    let tip = chain.tip();
    let point = ChainPoint {
        height: parent.height,
        prefix: parent.prefix,
    };
    let settlement = chain.witness(0, &[point]).map_err(|e| format!("{e:?}"))?;
    let wire_slots = carrier_slots(&settlement.fact, &spent).map_err(|e| format!("{e:?}"))?;
    let id = event_id(CONTEXT, txid, transition);
    let claims = outputs
        .iter()
        .enumerate()
        .map(|(i, output)| NoteClaim {
            context: CONTEXT,
            output: OutputId {
                event_id: id,
                output_index: i as u8,
            },
            commitment: output.note.commitment(monetary_hash),
            prefix: tip.prefix,
            height: tip.height,
            tx_position: settlement.fact.tx_position,
            event_rank: 0,
        })
        .collect();
    Ok(Event {
        label: "wallet-branch",
        action,
        body_height,
        parents: parents.to_vec(),
        inputs: vec![input.delivery()],
        outputs,
        spent: spent.to_vec(),
        parent_points: vec![point],
        tip,
        projected: ProjectedEvent {
            claims,
            pair: None,
            settlement,
            wire_slots,
            transition_digest: transition,
        },
    })
}

fn record_fork_output(
    root: &Path,
    profile: &mut Profile,
    keys: &Keys,
    event: &Event,
    slot: usize,
    verifier: &[u8],
) -> Result<(), String> {
    let ordinal = keys.ordinal.ok_or("missing branch ordinal")?;
    if usize::from(ordinal) != profile.hops.len() {
        return Err("branch fixture outputs are outside schedule order".into());
    }
    let dir = root.join(format!("w{ordinal:03}"));
    fs::DirBuilder::new()
        .mode(0o700)
        .create(&dir)
        .map_err(|e| e.to_string())?;
    write(&dir.join("keys"), &pack(keys)?)?;
    let file = root.join("public").join(format!("v{ordinal:03}"));
    write(&file, verifier)?;
    fs::set_permissions(file, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    profile.hops.push(Hop {
        claim: event.projected.claims[slot]
            .encode()
            .map_err(|e| format!("{e:?}"))?
            .to_vec(),
        transition: event.projected.transition_digest,
        txid: event.projected.settlement.fact.txid,
        funding: keys.funding(),
        inbox: XWingKem::keygen_from_seed(&keys.inbox),
        verifier_digest: sha3_256(verifier),
    });
    Ok(())
}

/// Extend an existing credited prefix using its verified final backup.
pub fn provision_fork(source: &Path, parent: u16, root: &Path) -> Result<(), String> {
    if !(1..=64).contains(&parent) {
        return Err("invalid fork parent ordinal".into());
    }
    let source_public = source.join("public");
    let parent_name = format!("w{parent:03}");
    let source_parent = source.join(&parent_name);
    let height = CHECKPOINT.height + u32::from(parent) + 1;
    let worker = super::Worker::open(&source_public, &source_parent, height)?;
    let _lock = super::storage::locked(&source_parent)?;
    let (input, proof, claim) = worker
        .previous(true)?
        .ok_or("missing verified fork parent")?;
    if worker.ordinal()? != parent || input.amount != 100 {
        return Err("unexpected fork parent identity or amount".into());
    }
    let verifier = worker.verifier(parent)?;
    let mut profile = Profile::load(&source_public)?;
    if profile.version != 1 || profile.hops.len() != usize::from(parent) + 1 {
        return Err("fork source must end at the credited linear parent".into());
    }
    let mut chain = profile.chain(height)?;
    let genesis = profile.genesis();
    let create = |path: &Path| {
        fs::DirBuilder::new()
            .mode(0o700)
            .create(path)
            .map_err(|e| e.to_string())
    };
    create(root)?;
    create(&root.join("public"))?;
    create(&root.join(&parent_name))?;
    for name in ["keys", "backup"] {
        write(
            &root.join(&parent_name).join(name),
            &read(&source_parent.join(name))?,
        )?;
    }
    write(
        &root.join("public").join(format!("v{parent:03}")),
        &verifier,
    )?;
    let route = ForkRoute { parent };
    let [left, right] = route.outputs();
    let keys = [Keys::new(Some(left))?, Keys::new(Some(right))?];
    let openings = [
        Opening::new(60, keys[0].funding())?,
        Opening::new(40, keys[1].funding())?,
    ];
    let split = append_branch_event(
        &mut profile,
        &mut chain,
        Action::Split,
        claim,
        &input,
        &openings,
    )?;
    let split_proofs = prove_fixture_split(&genesis, &split, (&verifier, &proof))?;
    for slot in 0..2 {
        record_fork_output(
            root,
            &mut profile,
            &keys[slot],
            &split,
            slot,
            &split_proofs[slot].verifier,
        )?;
    }
    let invoice = openings
        .iter()
        .map(|opening| Invoice {
            opening: opening.clone(),
            txid: split.projected.settlement.fact.txid,
        })
        .collect::<Vec<_>>();
    write(
        &root.join(&parent_name).join("split.invoice"),
        &pack(&invoice)?,
    )?;
    let mut tips: [(Opening, NoteClaim, FixtureProof); 2] = std::array::from_fn(|slot| {
        (
            openings[slot].clone(),
            split.projected.claims[slot],
            FixtureProof {
                proof: split_proofs[slot].proof.clone(),
                verifier: split_proofs[slot].verifier.clone(),
            },
        )
    });
    for offset in 3..=ForkRoute::LAST {
        let branch = usize::from(!ForkRoute::LEFT.contains(&offset));
        let (input, claim, proof) = &tips[branch];
        let ordinal = parent + offset;
        let key = Keys::new(Some(ordinal))?;
        let opening = Opening::new(input.amount, key.funding())?;
        let event = append_branch_event(
            &mut profile,
            &mut chain,
            Action::Pay,
            *claim,
            input,
            std::slice::from_ref(&opening),
        )?;
        let next = prove_fixture_event(&genesis, &event, Some((&proof.verifier, &proof.proof)))?;
        record_fork_output(root, &mut profile, &key, &event, 0, &next.verifier)?;
        let sender = if branch == 0 {
            &ForkRoute::LEFT[..]
        } else {
            &ForkRoute::RIGHT[..]
        };
        let prior = sender
            .windows(2)
            .find(|edge| edge[1] == offset)
            .ok_or("missing branch sender")?[0];
        let invoice = Invoice {
            opening: opening.clone(),
            txid: event.projected.settlement.fact.txid,
        };
        write(
            &root.join(format!("w{:03}", parent + prior)).join("invoice"),
            &pack(&invoice)?,
        )?;
        tips[branch] = (opening, event.projected.claims[0], next);
    }
    profile.version = 2;
    let path = root.join("public/fixture.profile");
    write(&path, &pack(&(profile, route))?)?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    println!("fork_parent={parent}");
    Ok(())
}
