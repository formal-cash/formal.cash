//! Experimental full-claim Ironwood Mint and Pay relations. No wallet dispatch.
//! The proof binds a receipt obligation. Only an independent chain view can discharge it.
use super::{
    compose, monetary,
    path_budget::{BudgetCircuit as Circuit, ExternalIdPacking},
    prepared, wire, Certified,
};
use crate::{
    in_circuit_recursion::FriVal,
    pcd::{
        application::Action,
        native::{self as app, Body, Genesis, Inclusion, OutputNote},
        settlement::hash_bytes,
    },
};
use fc_boundary::{
    pack_koala_root,
    pcd::{
        v2::{NoteClaim as Claim, RULESET, UNCONDITIONAL},
        OutputId,
    },
    Hash32,
};
use p3_circuit::{ExprId, StatementExport};
use p3_field::PrimeCharacteristicRing;
use std::{collections::BTreeSet, time::Instant};

pub(super) enum Continuation {}
enum Payment {}
type Bytes = Vec<ExprId>;

fn hash(c: &mut Circuit, tag: u32, b: &[ExprId]) -> Result<Bytes, String> {
    let digest = c.hash_bytes(tag, b)?;
    c.digest_bytes(digest)
}

// Compare two range-checked LE u32s without reducing a height into the field.
// Starting with a borrow implements strict inequality.
fn ordered(c: &mut Circuit, lo: &[ExprId], hi: &[ExprId], strict: bool) -> Result<(), String> {
    assert_eq!((lo.len(), hi.len()), (4, 4));
    let mut borrow = c.constant(strict as u32);
    let radix = c.constant(256);
    let one = c.constant(1);
    for (&a, &b) in lo.iter().zip(hi) {
        let n = c.builder.add(radix, b);
        let n = c.builder.sub(n, a);
        let n = c.builder.sub(n, borrow);
        let bits = c
            .builder
            .decompose_to_bits::<FriVal>(n, 9)
            .map_err(|e| e.to_string())?;
        borrow = c.builder.sub(one, bits[8]);
    }
    c.equal_bytes(&[borrow], &[0]);
    Ok(())
}

struct Note {
    amount: Bytes,
    commitment: Bytes,
    owner: Bytes,
    policy: Bytes,
}
fn note(c: &mut Circuit, context: &[ExprId], n: &OutputNote) -> Result<Note, String> {
    let amount = c.nonzero_amount(n.amount)?;
    let nonce = c.external_id(&n.nonce)?;
    let owner = c.external_id(&n.owner_seal)?;
    let policy = c.external_id(&n.policy_commitment)?;
    c.equal_bytes(&policy, &UNCONDITIONAL);
    let mut bytes = context.to_vec();
    bytes.extend(c.constants(b"FCN2"));
    bytes.push(c.constant(app::IRONWOOD_AUTH.into()));
    bytes.extend_from_slice(&amount);
    bytes.extend(nonce);
    bytes.extend_from_slice(&owner);
    bytes.extend_from_slice(&policy);
    let commitment = hash(c, app::NOTE, &bytes)?;
    Ok(Note {
        amount,
        commitment,
        owner,
        policy,
    })
}

fn export(c: &mut Circuit, bytes: &[ExprId], expected: &Claim) -> Result<(), String> {
    if bytes.len() != Claim::LEN {
        return Err("FCQ2 width".into());
    }
    let radix = c.constant(256);
    for pair in bytes.chunks_exact(2) {
        let word = c.builder.mul_add(pair[1], radix, pair[0]);
        c.exports.push(StatementExport::Base(word));
    }
    c.statement.extend(words(expected)?);
    Ok(())
}
fn words(q: &Claim) -> Result<Vec<FriVal>, String> {
    Ok(q.words()
        .map_err(|_| "invalid FCQ2")?
        .map(FriVal::from_u16)
        .to_vec())
}

struct Parent {
    bytes: Bytes,
    policy: Bytes,
}
fn pay_input(
    c: &mut Circuit,
    g: &Genesis,
    ctx: &[ExprId],
    prefix: &[ExprId],
    i: &app::Input<'_>,
    output: &Note,
) -> Result<(Bytes, Parent), String> {
    let (token, blind) = i.opening.witness();
    let token = c.external_id(&token.0)?;
    let mut preimage = c.constants(&g.parameters().0.scope().map_err(|_| "native scope")?);
    preimage.extend_from_slice(&token);
    preimage.extend(c.external_id(&blind)?);
    let seal = hash(c, app::SEAL, &preimage)?;
    let n = note(c, ctx, &i.note)?;
    c.equal(&n.owner, &seal);
    c.equal(&n.amount, &output.amount);
    let bytes = c.bytes(&i.claim.encode().map_err(|_| "parent encoding")?)?;
    c.equal(&bytes[..Claim::EVENT.start], prefix);
    c.equal_bytes(&[bytes[Claim::SLOT]], &[0]);
    c.equal(&bytes[Claim::COMMITMENT], &n.commitment);
    c.equal_bytes(&bytes[Claim::RANK], &[0, 0]);
    c.equal(&bytes[Claim::POLICY_OFFSET..], &n.policy);
    export(c, &bytes, &i.claim)?;
    Ok((
        token,
        Parent {
            bytes,
            policy: n.policy,
        },
    ))
}

// Mint and Pay are different compiled shapes. No selector is allocated.
fn relation(
    g: &Genesis,
    b: &Body<'_>,
    tx: &Inclusion<'_>,
    expected: &Claim,
) -> Result<Circuit, String> {
    let [out] = b.outputs else {
        return Err("one output required".into());
    };
    let [(index, observed)] = tx.actions else {
        return Err("one application Action required".into());
    };
    if tx.domain != g.domain() || expected.context != g.domain().context {
        return Err("unapproved native domain".into());
    }
    let mut c = Circuit::with_id_packing(ExternalIdPacking::U16);
    let ctx = c.constants(&app::context_bytes(g.domain().context));
    let mut prefix = c.constants(b"FCQ2");
    prefix.extend(c.constants(&RULESET.to_le_bytes()));
    prefix.extend_from_slice(&ctx);
    let output = note(&mut c, &ctx, out)?;
    let (profile, initial) = g.parameters();
    let (token, parent) = match (b.action, b.inputs) {
        (Action::Mint, []) => {
            // The approved Genesis constructor checks the cap. Pin its exact
            // issuance and initial note, independently of the prover.
            c.equal_bytes(&output.amount, &initial.amount.to_le_bytes());
            c.equal_bytes(
                &output.commitment,
                &initial
                    .commitment(g.domain().context)
                    .map_err(|_| "bad issuance")?,
            );
            (c.constants(&profile.authority.0), None)
        }
        (Action::Pay, [input]) => {
            let (nf, p) = pay_input(&mut c, g, &ctx, &prefix, input, &output)?;
            (nf, Some(p))
        }
        _ => return Err("unsupported native step".into()),
    };
    let count = parent.is_some() as u8;
    let observed = c.external_id(&observed.0)?;
    c.equal(&token, &observed);
    let body_height = c.bytes(&b.body_height.to_le_bytes())?;
    let height = c.bytes(&tx.height.to_le_bytes())?;
    let checkpoint = c.constants(&profile.checkpoint_height.to_le_bytes());
    ordered(&mut c, &checkpoint, &height, true)?;
    ordered(&mut c, &body_height, &height, false)?;
    let mut body = c.constants(b"FCT2");
    body.extend_from_slice(&ctx);
    body.push(c.constant(b.action as u32));
    body.extend(body_height.iter().copied());
    body.extend(c.constants(&[count, 1]));
    if let Some(p) = &parent {
        ordered(&mut c, &p.bytes[Claim::HEIGHT], &body_height, false)?;
        ordered(&mut c, &p.bytes[Claim::HEIGHT], &height, true)?;
        body.extend(hash(&mut c, app::CLAIM, &p.bytes)?);
    }
    body.extend_from_slice(&token);
    body.extend_from_slice(&output.commitment);
    if let Some(p) = &parent {
        body.extend_from_slice(&p.policy);
    }
    body.extend_from_slice(&output.policy);
    body.extend(c.constants(&[0; 8]));
    let transition = hash(&mut c, app::TRANSITION, &body)?;
    let direct = c.external_id(&tx.transition)?;
    c.equal(&transition, &direct);

    let position = c.bytes(&tx.position.to_le_bytes())?;
    let mut effect = c.constants(b"FCE2");
    effect.extend_from_slice(&ctx);
    effect.extend(c.external_id(&tx.block)?);
    effect.extend_from_slice(&height);
    effect.extend_from_slice(&position);
    effect.extend(c.external_id(&tx.txid)?);
    effect.push(c.constant(1));
    effect.extend(c.bytes(&index.to_le_bytes())?);
    effect.extend(token);
    effect.push(c.constant(count.into()));
    let mut lineage = ctx;
    lineage.push(c.constant(count.into()));
    if let Some(p) = parent {
        effect.extend_from_slice(&p.bytes[Claim::EVENT]);
        effect.push(p.bytes[Claim::SLOT]);
        lineage.extend_from_slice(&p.bytes[Claim::LINEAGE]);
    }
    effect.extend(transition);
    let event = hash(&mut c, app::EFFECT, &effect)?;
    lineage.extend_from_slice(&event);
    let root = hash(&mut c, app::LINEAGE, &lineage)?;
    let mut successor = prefix;
    successor.extend(event);
    successor.push(c.constant(0));
    successor.extend(output.commitment);
    successor.extend(root);
    successor.extend(height);
    successor.extend(position);
    successor.extend(c.constants(&[0, 0]));
    successor.extend(output.policy);
    export(&mut c, &successor, expected)?;
    Ok(c)
}

fn prove<K>(c: Circuit) -> Result<Certified<K>, String> {
    let start = Instant::now();
    let compiled = prepared::prepare_exports(c.builder, &c.exports, true)?;
    let prep = start.elapsed();
    let start = Instant::now();
    let mut runner = compiled.circuit.runner();
    runner
        .set_private_inputs(&c.witness)
        .map_err(|e| e.to_string())?;
    let traces = runner.run().map_err(|e| format!("native relation: {e}"))?;
    let proof = prepared::prove(&compiled.prover, &traces)?;
    Certified::checked(
        proof,
        compiled.prover.verifier(),
        c.statement,
        prep,
        start.elapsed(),
    )
}

const TAG: &[u8; 4] = b"FCI2";
pub const MAX_PAYMENTS: usize = 2;
fn pin(bytes: &[u8]) -> Hash32 {
    use sha3::{Digest, Sha3_256};
    Sha3_256::digest(bytes).into()
}

/// Provisioned locally. Never obtain these hashes from the payment packet.
pub struct Registry {
    pub genesis: Genesis,
    pub mint: Hash32,
    pub pay: Hash32,
    pub linked: [Hash32; MAX_PAYMENTS],
}

/// The verifier artifact may travel separately. It is checked against the
/// registry before decoding. The FCI2 package carries only statement and proof.
pub struct Packet {
    pub verifier: Vec<u8>,
    pub package: Vec<u8>,
}
fn packet(cert: Certified<Continuation>) -> Result<Packet, String> {
    Ok(Packet {
        package: wire::encode_continuation(TAG, &cert.claim, &cert.proof_bytes)?,
        verifier: cert.verifier_bytes,
    })
}
fn require_pin(bytes: &[u8], approved: Hash32) -> Result<(), String> {
    if pin(bytes) != approved {
        return Err("unapproved native verifier".into());
    }
    Ok(())
}

impl Registry {
    fn check_profile(&self, depth: usize, claim: &Claim, p: &Packet) -> Result<(), String> {
        if claim.context != self.genesis.domain().context || claim.output.output_index != 0 {
            return Err("foreign native claim".into());
        }
        let approved = match depth {
            0 => self.mint,
            1..=MAX_PAYMENTS => self.linked[depth - 1],
            _ => return Err("unsupported native depth".into()),
        };
        require_pin(&p.verifier, approved)
    }
    pub fn mint(
        &self,
        body: &Body<'_>,
        tx: &Inclusion<'_>,
        claim: &Claim,
    ) -> Result<Packet, String> {
        if body.action != Action::Mint {
            return Err("expected mint".into());
        }
        let result = packet(prove(relation(&self.genesis, body, tx, claim)?)?)?;
        self.check_profile(0, claim, &result)?;
        Ok(result)
    }
    pub fn pay(
        &self,
        parent: &Packet,
        prior: &[Inclusion<'_>],
        body: &Body<'_>,
        tx: &Inclusion<'_>,
        claim: &Claim,
    ) -> Result<Packet, String> {
        let [input] = body.inputs else {
            return Err("expected one parent".into());
        };
        if body.action != Action::Pay || !(1..=MAX_PAYMENTS).contains(&prior.len()) {
            return Err("unsupported payment".into());
        }
        let depth = prior.len();
        self.check_profile(depth - 1, &input.claim, parent)?;
        receipts(&self.genesis, prior, &input.claim)?;
        let (authority, verified) = wire::open_continuation(
            TAG,
            &parent.verifier,
            &parent.package,
            &words(&input.claim)?,
        )?;
        let step = prove::<Payment>(relation(&self.genesis, body, tx, claim)?)?;
        require_pin(&step.verifier_bytes, self.pay)?;
        let result = packet(compose::native_advance(
            monetary::imported_input(&authority, &verified)?,
            step.input(),
        )?)?;
        self.check_profile(depth, claim, &result)?;
        Ok(result)
    }

    /// The caller must project all inclusions from one independently validated
    /// canonical view. Recheck this path after any reorg.
    pub fn verify(&self, claim: &Claim, p: &Packet, path: &[Inclusion<'_>]) -> Result<(), String> {
        let depth = path.len().checked_sub(1).ok_or("missing mint")?;
        self.check_profile(depth, claim, p)?;
        receipts(&self.genesis, path, claim)?;
        let (authority, verified) =
            wire::open_continuation(TAG, &p.verifier, &p.package, &words(claim)?)?;
        if let Some(dir) = std::env::var_os("FC_PCD_FRI_QUERY_EXPORT") {
            let input = monetary::imported_input(&authority, &verified)?;
            let header = TAG.len() + Claim::WORDS * size_of::<u32>();
            super::opening_export::capture_outer_queries(
                std::path::Path::new(&dir),
                &p.package[header..],
                input.verifier,
                input.proof,
                input.claim,
            )?;
        }
        Ok(())
    }
}

fn receipts(g: &Genesis, path: &[Inclusion<'_>], claim: &Claim) -> Result<(), String> {
    if !(1..=MAX_PAYMENTS + 1).contains(&path.len()) || claim.context != g.domain().context {
        return Err("invalid receipt path".into());
    }
    let mut seen = BTreeSet::new();
    let mut parent = None;
    let mut root = None;
    let mut height = g.domain().checkpoint_height;
    for tx in path {
        let [(_, token)] = tx.actions else {
            return Err("expected one native seal".into());
        };
        if tx.domain != g.domain()
            || tx.height <= height
            || !seen.insert(token.0)
            || (parent.is_none() && *token != g.parameters().0.authority)
        {
            return Err("invalid native receipt".into());
        }
        let event_id = tx.effect_id(parent.into_iter());
        let mut lineage = app::context_bytes(tx.domain.context);
        lineage.push(parent.is_some() as u8);
        if let Some(previous) = root {
            lineage.extend(pack_koala_root(&previous).ok_or("invalid parent root")?);
        }
        lineage.extend(event_id);
        root = Some(hash_bytes(app::LINEAGE, &lineage));
        parent = Some(OutputId {
            event_id,
            output_index: 0,
        });
        height = tx.height;
    }
    if parent != Some(claim.output)
        || root != Some(claim.lineage)
        || height != claim.height
        || path.last().map(|tx| tx.position) != Some(claim.tx_position)
    {
        return Err("receipt differs from FCQ2".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
