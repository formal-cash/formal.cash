use std::fs;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::Path;

use fc_boundary::pcd::NoteClaim;
use fc_boundary::{CoinKind, Hash32, Seal, ZcashOutpoint, ZcashOutput, ZcashOutputKind};
use fc_csv::{Note, Policy, SpendAuth, ZcashV7Tx};
use fc_pcd::pcd::{
    application::{monetary_hash, Delivery, Genesis},
    backend::fri::prove_fixture_event,
    fixtures::{self, CHECKPOINT, CONTEXT},
    settlement::{SettlementIndex, ValidatedBlock},
};
use serde::{Deserialize, Serialize};

use super::storage::{load, nonce, pack, write};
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
}

impl Profile {
    pub fn load(dir: &Path) -> Result<Self, String> {
        let value: Self = load(&dir.join("fixture.profile"))?;
        if value.version != 1
            || !(2..=65).contains(&value.hops.len())
            || value.blocks.len() != value.hops.len()
        {
            return Err("unsupported fixture profile".into());
        }
        Ok(value)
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
        })?,
    )?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    Ok(())
}
