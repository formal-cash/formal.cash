//! Bounded FCQ2 branching profile. Edges name outputs, storage keys name
//! effects. Neither the verifier registry nor the chain view comes from a packet.
use super::*;
use fc_boundary::pcd::v2::{Envelope, PairClaim};
use std::collections::BTreeMap;

pub struct Receipt<'a> {
    pub action: Action,
    pub parents: Vec<OutputId>,
    pub tx: Inclusion<'a>,
}

pub type Dag<'a> = BTreeMap<Hash32, Receipt<'a>>;

pub struct ParentProof<'a> {
    pub packet: &'a Packet,
    pub receipts: &'a Dag<'a>,
}

pub(in crate::pcd::backend::fri) mod topology;
pub use topology::profile_binding as derived_profile_binding;
const PINS: &str = include_str!("../../../../../../../fixtures/pcd/v2/regtest-dag.txt");
const WORKLOAD: &str = include_str!("../../../../../../../fixtures/pcd/v2/regtest-workload.txt");

pub fn profile_binding() -> Hash32 {
    pin(&[PINS.as_bytes(), WORKLOAD.as_bytes()].concat())
}

/// Retained only for signing with PR 7 journals and their older recipients.
fn route(action: Action, slot: u8, parents: &[Hash32]) -> Result<Hash32, String> {
    type Key = (u8, u8, Vec<Hash32>);
    static ROUTES: std::sync::OnceLock<BTreeMap<Key, Hash32>> = std::sync::OnceLock::new();
    let routes = ROUTES.get_or_init(|| {
        let mut map = BTreeMap::new();
        for row in PINS.lines().chain(WORKLOAD.lines()) {
            let mut parts = row.split_whitespace();
            let (action, slot) = match parts.next() {
                Some("split0") => (Action::Split, 0),
                Some("split1") => (Action::Split, 1),
                Some("pay") => (Action::Pay, 0),
                Some("merge") => (Action::Merge, 0),
                _ => panic!("unknown compiled native route"),
            };
            let mut fields = parts
                .map(|s| fc_boundary::decode_hash32_hex(s).expect("compiled pin"))
                .collect::<Vec<_>>();
            let output = fields.pop().expect("compiled route");
            assert_eq!(fields.len(), action.arity().0);
            assert!(map.insert((action as u8, slot, fields), output).is_none());
        }
        map
    });
    routes
        .get(&(action as u8, slot, parents.to_vec()))
        .copied()
        .ok_or("unapproved native branch topology".into())
}

pub fn approved_outputs(action: Action, parents: &[Hash32]) -> Result<Vec<Hash32>, String> {
    if parents.len() != action.arity().0 {
        return Err("wrong proof arity".into());
    }
    (0..action.arity().1)
        .map(|i| route(action, i as u8, parents))
        .collect()
}

fn require_artifact(packet: &Packet, expected: &[u8]) -> Result<(), String> {
    if packet.verifier != expected {
        return Err("verifier differs from local compilation".into());
    }
    Ok(())
}

struct Checked {
    height: u32,
    lineage: Hash32,
    slots: usize,
    depth: usize,
}

impl Registry {
    /// Validate the exact union before deriving verifier artifacts. An effect reached
    /// through two different slots is hashed once. Every other repeated
    /// consumption, token, transaction or extra disconnected tip fails.
    fn check_dag(&self, claim: &Claim, dag: &Dag<'_>) -> Result<(Vec<u8>, usize), String> {
        let g = &self.genesis;
        if claim.context != g.domain().context || dag.is_empty() || dag.len() > Envelope::MAX_NODES
        {
            return Err("invalid receipt domain or count".into());
        }
        let mut rows: Vec<_> = dag.iter().collect();
        rows.sort_by_key(|(_, r)| r.tx.height);
        let mut consumed = BTreeSet::new();
        let mut referenced = BTreeSet::new();
        let mut tokens = BTreeSet::new();
        let mut transactions = BTreeSet::new();
        let mut verified = BTreeMap::<Hash32, Checked>::new();
        for &(&id, row) in &rows {
            let tx = &row.tx;
            let n = row.action.arity().0;
            if row.parents.len() != n
                || tx.actions.len() != n.max(1)
                || tx.domain != g.domain()
                || tx.height <= g.domain().checkpoint_height
                || !transactions.insert(tx.txid)
                || tx.effect_id(row.parents.iter().copied()) != id
                || (n == 0 && tx.actions[0].1 != g.parameters().0.authority)
                || (n == 2
                    && (row.parents[0] >= row.parents[1] || tx.actions[0].0 == tx.actions[1].0))
                || tx.actions.iter().any(|(_, t)| !tokens.insert(t.0))
            {
                return Err("invalid native receipt".into());
            }
            let mut preimage = app::context_bytes(claim.context);
            preimage.push(n as u8);
            let mut depth = 0;

            for p in &row.parents {
                let parent = verified
                    .get(&p.event_id)
                    .ok_or("missing or unordered parent")?;
                if parent.height >= tx.height || !consumed.insert(*p) {
                    return Err("invalid parent spend".into());
                }
                referenced.insert(p.event_id);
                if p.output_index as usize >= parent.slots {
                    return Err("missing parent slot".into());
                }
                preimage.extend(parent.lineage);
                depth = depth.max(parent.depth + 1);
            }
            if depth >= Envelope::MAX_DEPTH {
                return Err("native depth exceeded".into());
            }
            preimage.extend(id);
            verified.insert(
                id,
                Checked {
                    height: tx.height,
                    lineage: app::digest(app::LINEAGE, &preimage),
                    slots: row.action.arity().1,
                    depth,
                },
            );
        }
        let id = claim.output.event_id;
        let tip = verified.get(&id).ok_or("missing tip")?;
        if referenced.len() + 1 != dag.len()
            || referenced.contains(&id)
            || tip.height != claim.height
            || dag[&id].tx.position != claim.tx_position
            || Some(tip.lineage) != pack_koala_root(&claim.lineage)
        {
            return Err("receipt DAG differs from FCQ2".into());
        }
        if claim.output.output_index as usize >= tip.slots {
            return Err("wrong tip slot".into());
        }
        // Reject malformed, disconnected or mismatched histories before
        // spending CPU on any recursive compilation.
        require_pin(topology::mint(), self.mint)?;
        let mut artifacts = BTreeMap::<Hash32, Vec<Vec<u8>>>::new();
        for (&key, row) in rows {
            let children = row
                .parents
                .iter()
                .map(|p| artifacts[&p.event_id][p.output_index as usize].clone())
                .collect::<Vec<_>>();
            let outputs = if children.is_empty() {
                vec![topology::mint().to_vec()]
            } else {
                topology::outputs(row.action, &children)?
            };
            artifacts.insert(key, outputs);
        }
        Ok((
            artifacts[&id][claim.output.output_index as usize].clone(),
            tip.depth,
        ))
    }

    /// Check availability and envelope bounds before asking a signer to spend.
    /// This only establishes topology. Branch and receive verify actual proofs.
    pub fn preflight(&self, action: Action, parents: &[(&Claim, &Dag<'_>)]) -> Result<(), String> {
        if parents.len() != action.arity().0 || parents.is_empty() {
            return Err("wrong branch arity".into());
        }
        let mut nodes = BTreeSet::new();
        let mut inputs = Vec::new();
        for &(claim, dag) in parents {
            let (artifact, depth) = self.check_dag(claim, dag)?;
            if depth + 1 >= Envelope::MAX_DEPTH {
                return Err("native depth exceeded".into());
            }
            nodes.extend(dag.keys().copied());
            inputs.push(artifact);
        }
        if nodes.len() >= Envelope::MAX_NODES {
            return Err("native node count exceeded".into());
        }
        topology::outputs(action, &inputs).map(|_| ())
    }

    /// The caller obtains every Inclusion from one authenticated chain view.
    /// Returns the longest path length in edges, independent of table size.
    pub fn verify_dag(
        &self,
        claim: &Claim,
        packet: &Packet,
        dag: &Dag<'_>,
    ) -> Result<usize, String> {
        let (expected, depth) = self.check_dag(claim, dag)?;
        require_artifact(packet, &expected)?;
        wire::open_continuation(TAG, &packet.verifier, &packet.package, &words(claim)?)?;
        Ok(depth)
    }

    pub fn branch(
        &self,
        body: &Body<'_>,
        tx: &Inclusion<'_>,
        prior: &[ParentProof<'_>],
    ) -> Result<Vec<(Claim, Packet)>, String> {
        if prior.len() != body.inputs.len() {
            return Err("missing parent proof".into());
        }
        let mut pins = Vec::new();
        for (proof, i) in prior.iter().zip(body.inputs) {
            let (approved, _) = self.check_dag(&i.claim, proof.receipts)?;
            require_artifact(proof.packet, &approved)?;
            pins.push(approved);
        }
        let expected = topology::outputs(body.action, &pins)?;
        let packets = compose_step(
            &self.genesis,
            body,
            tx,
            &prior.iter().map(|i| i.packet).collect::<Vec<_>>(),
        )?;
        for ((_, p), approved) in packets.iter().zip(expected) {
            require_artifact(p, &approved)?;
        }
        Ok(packets)
    }
}

// Only the pinned Registry entry point exposes these continuations. The
// internal Pair never appears as a standalone spendable note.
fn compose_step(
    g: &Genesis,
    body: &Body<'_>,
    tx: &Inclusion<'_>,
    prior: &[&Packet],
) -> Result<Vec<(Claim, Packet)>, String> {
    let claims = body
        .expected_outputs(g, tx)
        .map_err(|_| "invalid branch transition")?;
    if prior.len() != body.inputs.len() || prior.is_empty() {
        return Err("bad predecessor count".into());
    }
    let verified = prior
        .iter()
        .zip(body.inputs)
        .map(|(p, i)| wire::open_continuation(TAG, &p.verifier, &p.package, &words(&i.claim)?))
        .collect::<Result<Vec<_>, String>>()?;
    let inputs = verified
        .iter()
        .map(|(a, v)| monetary::imported_input(a, v))
        .collect::<Result<Vec<_>, _>>()?;
    let step = prove::<Payment>(build_relation(g, body, tx, &claims, false)?)?;
    match (body.action, inputs.as_slice()) {
        (Action::Pay, [p]) => Ok(vec![(
            claims[0],
            packet(compose::native_advance(*p, step.input())?)?,
        )]),
        (Action::Split, [p]) => claims
            .into_iter()
            .enumerate()
            .map(|(slot, q)| {
                Ok((
                    q,
                    packet(compose::native_projection(*p, step.input(), slot)?)?,
                ))
            })
            .collect(),
        (Action::Merge, [l, r]) => {
            PairClaim::new([body.inputs[0].claim, body.inputs[1].claim])
                .map_err(|_| "unordered native pair")?;
            let pair = compose::native_pair(*l, *r)?;
            Ok(vec![(
                claims[0],
                packet(compose::native_merge(&pair, step.input())?)?,
            )])
        }
        _ => Err("invalid native branch".into()),
    }
}

#[cfg(test)]
mod tests;
