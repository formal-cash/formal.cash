use std::collections::{BTreeMap, BTreeSet};

use fc_boundary::ZcashOutpoint;
use fc_pcd::pcd::fixtures::CHECKPOINT;

use super::*;

struct Output {
    ordinal: u16,
    claim: NoteClaim,
    carrier: ZcashOutpoint,
    amount: u64,
}

fn verify_archived(run: &Path, phase: &str, ordinal: u16, height: u32) -> Result<Output, String> {
    let fixture = run.join(phase).join("fixture");
    let public = fixture.join("public");
    let wallet = fixture.join(format!("w{ordinal:03}"));
    let worker = Worker::open(&public, &wallet, height)?;
    let (opening, _, claim) = worker
        .previous(false)?
        .ok_or("missing archived qualification output")?;
    if worker.ordinal()? != ordinal {
        return Err("qualification output identity differs from its wallet".into());
    }
    Ok(Output {
        ordinal,
        claim,
        carrier: opening.outpoint(),
        amount: opening.amount,
    })
}

/// Reverify the actual archived proofs and replay the canonical fixture's
/// carrier effects independently of the sender operations.
pub fn audit_qualification(run: &Path) -> Result<(), String> {
    const PREFIX: u16 = 64;
    const LAST: u16 = 79;
    let final_height = CHECKPOINT.height + u32::from(LAST);
    let profile = Profile::load(&run.join("merge/fixture/public"))?;
    let route = profile.merge_route()?;
    if route.parent != PREFIX || route.final_recipient() != LAST {
        return Err("expected the 64-hop qualification profile".into());
    }
    let mut by_height = BTreeMap::<u32, Vec<Output>>::new();
    for ordinal in 0..=LAST {
        let (phase, height) = match ordinal {
            0..=64 => ("prefix", 265),
            65..=77 => ("fork", 277),
            _ => ("merge", final_height),
        };
        let output = verify_archived(run, phase, ordinal, height)?;
        if output.claim != profile.hop(ordinal)?.claim()? {
            return Err(format!(
                "archived claim outside the final profile at wallet {ordinal}"
            ));
        }
        by_height
            .entry(output.claim.height)
            .or_default()
            .push(output);
    }

    let chain = profile.chain(final_height)?;
    let mut live = BTreeMap::<(Hash32, u32), Output>::new();
    let mut seen = BTreeSet::new();
    let mut output_ids = BTreeSet::new();
    let mut events = BTreeSet::new();
    let mut consumed_notes = 0;
    let authority = profile.genesis().authority.outpoint;
    for height in CHECKPOINT.height + 1..=final_height {
        let outputs = by_height
            .remove(&height)
            .ok_or("missing qualification event")?;
        let [fact] = chain.facts_at(height).ok_or("missing indexed block")? else {
            return Err(format!(
                "expected exactly one settlement fact at height {height}"
            ));
        };
        let event = outputs[0].claim.output.event_id;
        if !events.insert(event)
            || !outputs.iter().enumerate().all(|(i, note)| {
                note.claim.output.event_id == event
                    && usize::from(note.claim.output.output_index) == i
            })
        {
            return Err(format!(
                "invalid event identity or output slots at height {height}"
            ));
        }
        let arity = match height {
            266 => (1, 2),
            278 => (2, 1),
            _ => (1, 1),
        };
        let inputs: Vec<_> = fact
            .consumed
            .iter()
            .flatten()
            .map(|input| input.outpoint)
            .collect();
        if (inputs.len(), outputs.len()) != arity
            || outputs
                .iter()
                .any(|note| note.claim.tx_position != fact.tx_position)
        {
            return Err(format!(
                "settlement arity or position mismatch at height {height}"
            ));
        }
        let mut input_slots = Vec::new();
        let incoming = if height == CHECKPOINT.height + 1 {
            if inputs != [authority] {
                return Err("wrong mint authority input".into());
            }
            profile.amount
        } else {
            consumed_notes += inputs.len();
            inputs.iter().try_fold(0_u64, |sum, input| {
                let spent = live
                    .remove(&(input.txid, input.vout))
                    .ok_or("settlement spends a carrier outside the live map")?;
                input_slots.push((
                    spent.claim.height - CHECKPOINT.height - 1,
                    spent.claim.output.output_index,
                ));
                sum.checked_add(spent.amount)
                    .ok_or("consumed amount overflow")
            })?
        };
        let outgoing = outputs.iter().try_fold(0_u64, |sum, output| {
            sum.checked_add(output.amount)
                .ok_or("output amount overflow")
        })?;
        if outgoing != incoming || (height == 266 && outputs.iter().map(|o| o.amount).ne([60, 40]))
        {
            return Err(format!("value changed at height {height}"));
        }
        let issued = outputs
            .iter()
            .map(|note| format!("{}:{}", note.ordinal, note.amount))
            .collect::<Vec<_>>()
            .join(",");
        input_slots.sort_unstable();
        let input_trace = input_slots
            .into_iter()
            .map(|(event, slot)| format!("{event}:{slot}"))
            .collect::<Vec<_>>()
            .join(",");
        let output_trace = outputs
            .iter()
            .map(|note| note.amount.to_string())
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "event_trace={} inputs={input_trace} outputs={output_trace}",
            height - CHECKPOINT.height - 1
        );
        for note in outputs {
            let key = (note.carrier.txid, note.carrier.vout);
            if note.carrier == authority
                || !seen.insert(key)
                || !output_ids.insert(note.claim.output)
            {
                return Err("repeated carrier or output identity".into());
            }
            live.insert(key, note);
        }
        let balance: u64 = live.values().map(|note| note.amount).sum();
        if balance != profile.amount {
            return Err(format!("live value changed at height {height}"));
        }
        let mut active: Vec<_> = live.values().map(|note| note.ordinal).collect();
        active.sort_unstable();
        println!("height={height} event={} outputs={issued} live_wallets={active:?} live_amount={balance}",
                 fc_boundary::encode_hex(&event));
    }
    let final_note = live.values().next().ok_or("no final live output")?;
    if !by_height.is_empty()
        || events.len() != 79
        || output_ids.len() != 80
        || consumed_notes != 79
        || live.len() != 1
        || final_note.ordinal != LAST
        || final_note.amount != 100
        || chain.has_spend_since_checkpoint(&final_note.carrier)
    {
        return Err(
            "qualification ledger totals or G's live output differ from the schedule".into(),
        );
    }
    println!("events=79 outputs=80 consumed_notes=79 live_outputs=1 owner=G amount=100");
    Ok(())
}
