//! Branching FCW2 wallet. Two reservations held by one receiver can be
//! spent together in one journal transaction without exporting openings.
use super::*;
use fc_boundary::pcd::{v2::Receipt as Row, OutputId};
use fc_pcd::pcd::backend::fri::native::dag::{self, Dag, ParentProof, Receipt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Evidence {
    position: Position,
    txid: Hash32,
    kind: u8,
    indices: Vec<u32>,
}

impl Evidence {
    fn action(&self) -> Result<Action> {
        match self.kind {
            1 => Ok(Action::Mint),
            2 => Ok(Action::Pay),
            3 => Ok(Action::Split),
            4 => Ok(Action::Merge),
            _ => Err("unknown receipt kind".into()),
        }
    }

    fn select(&self, c: &dyn Chain) -> Result<(Vec<(u32, Token)>, Hash32)> {
        let (p, tx) = c
            .transaction(self.txid)?
            .ok_or("detached native ancestor")?;
        if p != self.position
            || tx.txid != self.txid
            || p.height > c.height()
            || p.height > tx.expiry
            || self.indices.len() != self.action()?.arity().0.max(1)
        {
            return Err("invalid native position or arity".into());
        }
        let mut actions = vec![];
        for &index in &self.indices {
            let token = Token(
                *tx.ironwood
                    .get(index as usize)
                    .ok_or("missing Ironwood slot")?,
            );
            if tx.check(token, tx.transition)? != index || c.spender(token)? != Some(self.txid) {
                return Err("unselected native input".into());
            }
            actions.push((index, token));
        }
        Ok((actions, tx.transition))
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Fact {
    evidence: Evidence,
    parents: Vec<OutputId>,
    actions: Vec<(u32, Token)>,
    transition: Hash32,
}

impl Fact {
    fn tx(&self, domain: SettlementDomain) -> Inclusion<'_> {
        let p = self.evidence.position;
        Inclusion {
            domain,
            position: p.index,
            block: p.block,
            height: p.height,
            txid: self.evidence.txid,
            actions: &self.actions,
            transition: self.transition,
        }
    }
}

type Facts = BTreeMap<Hash32, Fact>;

fn graph(facts: &Facts, domain: SettlementDomain) -> Result<Dag<'_>> {
    facts
        .iter()
        .map(|(&id, f)| {
            Ok((
                id,
                Receipt {
                    action: f.evidence.action()?,
                    parents: f.parents.clone(),
                    tx: f.tx(domain),
                },
            ))
        })
        .collect()
}

fn table<'a>(facts: &Facts, encoded: &'a [Vec<u8>]) -> Result<Vec<Row<'a>>> {
    let indices: BTreeMap<_, _> = facts
        .keys()
        .enumerate()
        .map(|(i, &id)| (id, i as u16))
        .collect();
    facts
        .iter()
        .zip(encoded)
        .map(|((&effect_id, f), bytes)| {
            let parents = f
                .parents
                .iter()
                .map(|p| {
                    Ok((
                        *indices.get(&p.event_id).ok_or("missing parent")?,
                        p.output_index,
                    ))
                })
                .collect::<Result<_>>()?;
            Ok(Row {
                effect_id,
                parents,
                evidence: bytes,
            })
        })
        .collect()
}

struct Coin {
    index: usize,
    note: OutputNote,
    claim: NoteClaim,
    packet: Packet,
    facts: Facts,
    ack: Hash32,
}

fn union(coins: &[Coin]) -> Result<Facts> {
    let mut facts = Facts::new();
    let mut used = BTreeSet::new();
    let mut tokens = BTreeSet::new();
    let mut txids = BTreeSet::new();
    for coin in coins {
        for (&id, f) in &coin.facts {
            if let Some(existing) = facts.get(&id) {
                if existing != f {
                    return Err("conflicting evidence for shared effect".into());
                }
                continue;
            }
            if !txids.insert(f.evidence.txid)
                || f.parents.iter().any(|p| !used.insert(*p))
                || f.actions.iter().any(|(_, t)| !tokens.insert(t.0))
            {
                return Err("incompatible receipt histories".into());
            }
            facts.insert(id, f.clone());
        }
    }
    if coins.iter().any(|coin| !used.insert(coin.claim.output)) {
        return Err("duplicate or consumed merge parent".into());
    }
    Ok(facts)
}

#[derive(Serialize, Deserialize)]
struct Destination {
    invoice: Invoice,
    amount: u64,
    random: Hash32,
}
#[derive(Serialize, Deserialize)]
struct Transfer {
    destinations: Vec<Destination>,
    height: u32,
    preimage: Vec<u8>,
    transition: Hash32,
    tokens: Vec<Hash32>,
    signed: Vec<u8>,
    txid: Hash32,
    expiry: u32,
    anchor: Option<Evidence>,
    outboxes: Vec<Outbox>,
}

#[derive(Serialize, Deserialize)]
struct Saved {
    wire: Vec<u8>,
    tip: Hash32,
    positions: Vec<(Hash32, Position)>,
}
type State = Journal<Vec<Reservation>, Vec<Option<Saved>>, Transfer>;

#[derive(PartialEq, Eq, Debug)]
pub enum Status {
    Submitted,
    Confirmed,
    Expired,
    Conflict,
    Orphaned,
    Acknowledged,
    /// Only unacknowledged outputs, indexed by their original output slot.
    Deliver(Vec<(usize, Vec<u8>)>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Routes {
    Derived,
    Legacy,
}

/// One successfully checked history. No serialization or caller-supplied
/// facts. The anchor is the unique tip, strictly above every ancestor.
#[derive(Default)]
pub struct VerificationSession {
    anchor: Option<(SettlementDomain, Position)>,
    facts: Facts,
    reused: usize,
}

impl VerificationSession {
    pub fn reused_receipts(&self) -> usize {
        self.reused
    }

    fn selected(&self, c: &dyn Chain) -> Result<bool> {
        let Some((domain, tip)) = self.anchor else {
            return Ok(false);
        };
        Ok(domain == c.domain()
            && tip.height <= c.height()
            && c.selected_block(tip.height)? == Some(tip.block))
    }
}

pub struct DagWallet<'a>(Wallet<'a>, Routes, std::cell::RefCell<VerificationSession>);

impl<'a> DagWallet<'a> {
    fn connect(local: &'a Path, backup: &'a Path, key: Hash32, routes: Routes) -> Result<Self> {
        let mut w = Wallet::connect(local, backup, key)?;
        w.profile.profile_id = sha3_256(&pack(&(
            b"native-dag-1",
            w.profile.profile_id,
            if routes == Routes::Legacy {
                dag::profile_binding()
            } else {
                dag::derived_profile_binding()
            },
        ))?);
        w.profile.max_layer = Some((Envelope::MAX_DEPTH - 1) as u16);
        Ok(Self(w, routes, Default::default()))
    }

    /// Empty inventory provisions the mint. Two tokens provision a merger.
    pub fn create(
        local: &'a Path,
        backup: &'a Path,
        key: Hash32,
        tokens: &[Token],
    ) -> Result<Self> {
        let w = Self::connect(local, backup, key, Routes::Derived)?;
        w.0.storage.initialize()?;
        if tokens.len() > 2 || (tokens.len() == 2 && tokens[0] == tokens[1]) {
            return Err("invalid native inventory".into());
        }
        let mut j = State {
            identity: nonce()?,
            revision: 0,
            receive: tokens
                .iter()
                .map(|&t| w.0.reserve(t))
                .collect::<Result<_>>()?,
            credit: tokens.iter().map(|_| None).collect(),
            pending: None,
        };
        w.0.save(&mut j)?;
        Ok(w)
    }

    pub fn open(local: &'a Path, backup: &'a Path, key: Hash32) -> Result<Self> {
        let w = Self::connect(local, backup, key, Routes::Derived)?;
        w.load()?;
        Ok(w)
    }
    /// Explicit recovery for PR 7 stores. Their invoices still require pinned routes.
    pub fn open_pr7(local: &'a Path, backup: &'a Path, key: Hash32) -> Result<Self> {
        let w = Self::connect(local, backup, key, Routes::Legacy)?;
        w.load()?;
        Ok(w)
    }
    fn load(&self) -> Result<State> {
        self.0.load_as()
    }
    pub fn domain(&self) -> SettlementDomain {
        self.0.domain()
    }

    pub fn invoice(&self, c: &dyn Chain, index: usize) -> Result<Invoice> {
        self.0.check_chain(c)?;
        let j = self.load()?;
        let r = j.receive.get(index).ok_or("unknown reservation")?;
        if j.credit[index].is_some() || c.spender(Token(r.token))?.is_some() {
            return Err("unavailable seal".into());
        }
        self.0.invoice_for(r)
    }

    fn read_coin(
        &self,
        c: &dyn Chain,
        index: usize,
        r: &Reservation,
        wire: &[u8],
        session: &mut VerificationSession,
    ) -> Result<Coin> {
        let plain = self.0.decrypt(r, wire)?;
        let env = Envelope::decode(&plain, self.domain().context, &self.0.profile)
            .map_err(|_| "invalid branch envelope")?;
        let (packet, note, ack) = self.0.payload(r, &env)?;
        let mut facts = Facts::new();
        let selected = session.selected(c)?;
        let mut reused = 0;
        for row in &env.receipts {
            let evidence: Evidence = unpack(row.evidence)?;
            if pack(&evidence)? != row.evidence {
                return Err("noncanonical branch locator".into());
            }
            let parents = row
                .parents
                .iter()
                .map(|&(i, output_index)| OutputId {
                    event_id: env.receipts[i as usize].effect_id,
                    output_index,
                })
                .collect();
            if selected {
                if let Some(f) = session.facts.get(&row.effect_id) {
                    if f.evidence != evidence || f.parents != parents {
                        return Err("changed receipt for cached effect".into());
                    }
                    facts.insert(row.effect_id, f.clone());
                    reused += 1;
                    continue;
                }
            }
            let (actions, transition) = evidence.select(c)?;
            facts.insert(
                row.effect_id,
                Fact {
                    evidence,
                    parents,
                    actions,
                    transition,
                },
            );
        }
        let depth =
            self.0
                .registry
                .verify_dag(&env.claim, &packet, &graph(&facts, self.domain())?)?;
        if env.layer != Some(depth as u16) {
            return Err("wrong receipt depth".into());
        }
        session.anchor = Some((
            self.domain(),
            facts[&env.claim.output.event_id].evidence.position,
        ));
        session.facts = facts.clone();
        session.reused = reused;
        Ok(Coin {
            index,
            claim: env.claim,
            packet,
            note,
            ack,
            facts,
        })
    }

    pub fn receive(&self, c: &dyn Chain, index: usize, wire: &[u8]) -> Result<Hash32> {
        self.receive_with_session(c, index, wire, &mut self.2.borrow_mut())
    }

    /// Share a bounded history across successive receiving wallets. Every
    /// delivery still checks its own proof, DAG, invoice and spend status.
    pub fn receive_with_session(
        &self,
        c: &dyn Chain,
        index: usize,
        wire: &[u8],
        session: &mut VerificationSession,
    ) -> Result<Hash32> {
        self.0.check_chain(c)?;
        let mut j = self.load()?;
        let r = j.receive.get(index).ok_or("unknown reservation")?;
        let coin = self.read_coin(c, index, r, wire, session)?;
        let tip = coin.facts[&coin.claim.output.event_id].evidence.txid;
        if let Some(saved) = &j.credit[index] {
            if saved.wire == wire {
                return Ok(coin.ack);
            }
            if j.pending.is_some() || saved.tip != tip {
                return Err("invoice already used".into());
            }
        }
        if c.spender(Token(r.token))?.is_some() {
            return Err("spent receiver token".into());
        }
        let positions = coin
            .facts
            .values()
            .map(|f| (f.evidence.txid, f.evidence.position))
            .collect();
        j.credit[index] = Some(Saved {
            wire: wire.to_vec(),
            tip,
            positions,
        });
        self.0.save(&mut j)?;
        Ok(coin.ack)
    }

    fn coins(&self, j: &State, c: &dyn Chain) -> Result<Vec<Coin>> {
        let mut coins = vec![];
        for (i, saved) in j.credit.iter().enumerate() {
            if let Some(s) = saved {
                coins.push(self.read_coin(
                    c,
                    i,
                    &j.receive[i],
                    &s.wire,
                    &mut self.2.borrow_mut(),
                )?);
            }
        }
        coins.sort_by_key(|coin| coin.claim.output);
        union(&coins)?;
        Ok(coins)
    }

    pub fn spendable(&self, c: &dyn Chain) -> Result<u64> {
        self.0.check_chain(c)?;
        let j = self.load()?;
        if j.pending.is_some() {
            return Ok(0);
        }
        let mut total = 0u64;
        for coin in self.coins(&j, c)? {
            if c.spender(Token(j.receive[coin.index].token))?.is_none() {
                total = total
                    .checked_add(coin.note.amount)
                    .ok_or("amount overflow")?;
            }
        }
        Ok(total)
    }

    fn with_body<T>(
        &self,
        j: &State,
        coins: &[Coin],
        dest: &[Destination],
        height: u32,
        run: impl FnOnce(&Body<'_>, &[Token]) -> Result<T>,
    ) -> Result<T> {
        if coins.len() != j.receive.len() {
            return Err("incomplete inventory".into());
        }
        let action = match (coins.len(), dest.len()) {
            (0, 1) => Action::Mint,
            (1, 1) => Action::Pay,
            (1, 2) => Action::Split,
            (2, 1) => Action::Merge,
            _ => return Err("invalid branch arity".into()),
        };
        let g = &self.0.registry.genesis;
        let (profile, initial) = g.parameters();
        if self.1 == Routes::Legacy && action != Action::Mint {
            let pins = coins
                .iter()
                .map(|q| sha3_256(&q.packet.verifier))
                .collect::<Vec<_>>();
            dag::approved_outputs(action, &pins)?;
        }
        let outputs = dest
            .iter()
            .map(|d| {
                OutputNote::new(
                    d.amount,
                    if action == Action::Mint {
                        initial.nonce
                    } else {
                        d.random
                    },
                    d.invoice.seal,
                )
            })
            .collect::<Vec<_>>();
        if outputs
            .iter()
            .any(|o| coins.iter().any(|q| q.note.owner_seal == o.owner_seal))
        {
            return Err("reused owner seal".into());
        }
        let mut tokens = coins
            .iter()
            .map(|q| Token(j.receive[q.index].token))
            .collect::<Vec<_>>();
        if action == Action::Mint {
            tokens.push(profile.authority);
        }
        let openings = j
            .receive
            .iter()
            .map(Reservation::opening)
            .collect::<Vec<_>>();
        let inputs = coins
            .iter()
            .map(|q| Input {
                claim: q.claim,
                note: q.note,
                opening: &openings[q.index],
            })
            .collect::<Vec<_>>();
        run(
            &Body {
                action,
                body_height: height,
                inputs: &inputs,
                outputs: &outputs,
            },
            &tokens,
        )
    }

    /// All inventory entries are consumed together in canonical output-ID
    /// order. The signer may reorder Ironwood actions and add fee inputs.
    pub fn prepare(
        &self,
        c: &dyn Chain,
        outputs: &[(Invoice, u64)],
        sign: impl FnOnce(&[Token], Hash32) -> Result<Vec<u8>>,
    ) -> Result<Hash32> {
        self.0.check_chain(c)?;
        let mut j = self.load()?;
        if j.pending.is_some() || outputs.len() > 2 {
            return Err("reserved input or bad output count".into());
        }
        let coins = self.coins(&j, c)?;
        let mut dest = vec![];
        for (invoice, amount) in outputs {
            if invoice.profile != self.0.profile.profile_id {
                return Err("wrong invoice profile".into());
            }
            XWingKem::encaps(&invoice.inbox).map_err(|_| "invalid invoice key")?;
            dest.push(Destination {
                invoice: invoice.clone(),
                amount: *amount,
                random: nonce()?,
            });
        }
        let height = c.height();
        let (tokens, preimage, transition, signed, effect) =
            self.with_body(&j, &coins, &dest, height, |body, tokens| {
                let g = &self.0.registry.genesis;
                let preimage = body.encode(g).map_err(|_| "invalid monetary transition")?;
                let transition = body
                    .transition_digest(g)
                    .map_err(|_| "invalid commitment")?;
                for &t in tokens {
                    if c.spender(t)?.is_some() {
                        return Err("spent source".into());
                    }
                }
                if body.action != Action::Mint {
                    let dags = coins
                        .iter()
                        .map(|coin| graph(&coin.facts, self.domain()))
                        .collect::<Result<Vec<_>>>()?;
                    let inputs = coins
                        .iter()
                        .zip(&dags)
                        .map(|(coin, dag)| (&coin.claim, dag))
                        .collect::<Vec<_>>();
                    self.0.registry.preflight(body.action, &inputs)?;
                }
                let signed = sign(tokens, transition)?;
                if signed.is_empty() || signed.len() > LIMIT / 2 {
                    return Err("bad signed length".into());
                }
                let effect = c.inspect(&signed)?;
                for &t in tokens {
                    effect.check(t, transition)?;
                }
                if effect.expiry <= height {
                    return Err("expired transaction".into());
                }
                Ok((
                    tokens.iter().map(|t| t.0).collect(),
                    preimage,
                    transition,
                    signed,
                    effect,
                ))
            })?;
        let txid = effect.txid;
        j.pending = Some(Transfer {
            destinations: dest,
            height,
            preimage,
            transition,
            tokens,
            signed,
            txid,
            expiry: effect.expiry,
            anchor: None,
            outboxes: vec![],
        });
        self.0.save(&mut j)?;
        Ok(txid)
    }

    fn invalidate(&self, j: &mut State, status: Status) -> Result<Status> {
        let p = j.pending.as_mut().ok_or("missing spend")?;
        if p.anchor.take().is_some() {
            p.outboxes.clear();
            self.0.save(j)?;
        }
        Ok(status)
    }

    pub fn resume(&self, c: &dyn Chain) -> Result<Status> {
        self.0.check_chain(c)?;
        let mut j = self.load()?;
        let p = j.pending.as_ref().ok_or("no reserved transfer")?;
        for saved in j.credit.iter().flatten() {
            // The journal was written only after checking one exact DAG.
            // Its selected tip commits to every earlier recorded position.
            let (_, tip) = saved
                .positions
                .iter()
                .find(|(id, _)| *id == saved.tip)
                .ok_or("missing saved tip")?;
            if tip.height <= c.height() {
                if let Some(block) = c.selected_block(tip.height)? {
                    if block != tip.block {
                        return self.invalidate(&mut j, Status::Orphaned);
                    }
                    continue;
                }
            }
            for &(txid, pos) in &saved.positions {
                if c.transaction(txid)?.map(|v| v.0) != Some(pos) {
                    return self.invalidate(&mut j, Status::Orphaned);
                }
            }
        }
        let coins = self.coins(&j, c)?;
        let mut spent = 0;
        for &token in &p.tokens {
            if let Some(id) = c.spender(Token(token))? {
                if id != p.txid {
                    return self.invalidate(&mut j, Status::Conflict);
                }
                spent += 1;
            }
        }
        let Some((position, effect)) = c.transaction(p.txid)? else {
            if spent != 0 {
                return Err("incomplete chain view".into());
            }
            if p.anchor.is_some() {
                return self.invalidate(&mut j, Status::Orphaned);
            }
            if c.height() >= p.expiry {
                return Ok(Status::Expired);
            }
            if c.height() < p.height {
                return Ok(Status::Orphaned);
            }
            c.submit(&p.signed)?;
            return Ok(Status::Submitted);
        };
        if spent != p.tokens.len()
            || effect.txid != p.txid
            || effect.expiry != p.expiry
            || position.height > c.height().min(p.expiry)
            || position.height < p.height
            || coins
                .iter()
                .any(|coin| coin.claim.height >= position.height)
        {
            return Err("invalid selected transaction".into());
        }
        let indices = p
            .tokens
            .iter()
            .map(|&t| effect.check(Token(t), p.transition))
            .collect::<Result<_>>()?;
        let kind = self.with_body(&j, &coins, &p.destinations, p.height, |b, _| {
            Ok(b.action as u8)
        })?;
        let anchor = Evidence {
            position,
            txid: p.txid,
            kind,
            indices,
        };
        if p.anchor.as_ref() != Some(&anchor) {
            let pending = j.pending.as_mut().unwrap();
            pending.anchor = Some(anchor);
            pending.outboxes.clear();
            self.0.save(&mut j)?;
            return Ok(Status::Confirmed);
        }
        if p.outboxes.is_empty() {
            let outboxes = self.prove(&j, p, &coins, anchor, c)?;
            j.pending.as_mut().unwrap().outboxes = outboxes;
            self.0.save(&mut j)?;
        }
        let wires = j
            .pending
            .unwrap()
            .outboxes
            .into_iter()
            .enumerate()
            .filter(|(_, o)| !o.acknowledged)
            .map(|(i, o)| (i, o.wire))
            .collect::<Vec<_>>();
        Ok(if wires.is_empty() {
            Status::Acknowledged
        } else {
            Status::Deliver(wires)
        })
    }

    fn prove(
        &self,
        j: &State,
        p: &Transfer,
        coins: &[Coin],
        anchor: Evidence,
        c: &dyn Chain,
    ) -> Result<Vec<Outbox>> {
        self.with_body(j, coins, &p.destinations, p.height, |body, tokens| {
            let registry = &self.0.registry;
            if body
                .encode(&registry.genesis)
                .map_err(|_| "invalid recovery body")?
                != p.preimage
                || !tokens.iter().map(|t| t.0).eq(p.tokens.iter().copied())
            {
                return Err("recovery mismatch".into());
            }
            let mut facts = union(coins)?;
            let parents = coins
                .iter()
                .map(|coin| coin.claim.output)
                .collect::<Vec<_>>();
            let (actions, transition) = anchor.select(c)?;
            let tip = Fact {
                evidence: anchor,
                parents,
                actions,
                transition,
            };
            let tx = tip.tx(self.domain());
            let start = std::time::Instant::now();
            let proofs = if body.action == Action::Mint {
                let claim = body
                    .expected_outputs(&registry.genesis, &tx)
                    .map_err(|_| "invalid mint")?[0];
                vec![(claim, registry.mint(body, &tx, &claim)?)]
            } else {
                let dags = coins
                    .iter()
                    .map(|coin| graph(&coin.facts, self.domain()))
                    .collect::<Result<Vec<_>>>()?;
                let prior = coins
                    .iter()
                    .zip(&dags)
                    .map(|(coin, receipts)| ParentProof {
                        packet: &coin.packet,
                        receipts,
                    })
                    .collect::<Vec<_>>();
                registry.branch(body, &tx, &prior)?
            };
            let fri_micros = start.elapsed().as_micros() as u64;
            if facts.insert(proofs[0].0.output.event_id, tip).is_some() {
                return Err("duplicate tip".into());
            }
            let mut encoded = Vec::new();
            for f in facts.values() {
                if f.evidence.select(c)? != (f.actions.clone(), f.transition) {
                    return Err("chain changed while proving".into());
                }
                encoded.push(pack(&f.evidence)?);
            }
            let dag = graph(&facts, self.domain())?;
            proofs
                .into_iter()
                .enumerate()
                .map(|(slot, (q, packet))| {
                    let depth = registry.verify_dag(&q, &packet, &dag)?;
                    let mut out = self.0.wrap(
                        &p.destinations[slot].invoice,
                        body.outputs[slot],
                        &q,
                        packet,
                        table(&facts, &encoded)?,
                        depth,
                    )?;
                    out.metrics.fri_micros = fri_micros;
                    Ok(out)
                })
                .collect()
        })
    }

    pub fn acknowledge(&self, c: &dyn Chain, slot: usize, ack: Hash32) -> Result<()> {
        let mut j = self.load()?;
        let out = j
            .pending
            .as_mut()
            .and_then(|p| p.outboxes.get_mut(slot))
            .ok_or("no delivery for slot")?;
        if out.ack != ack {
            return Err("wrong slot acknowledgment".into());
        }
        if !matches!(self.resume(c)?, Status::Deliver(_) | Status::Acknowledged) {
            return Err("stale delivery".into());
        }
        out.acknowledged = true;
        self.0.save(&mut j)
    }
}

#[cfg(test)]
mod tests;
