//! Public Regtest fixtures only. The driver feeds canonical, independently
//! re-read transaction effects in response to each requested transfer.
use fc_boundary::{
    pcd::Network,
    settlement::{IronwoodNullifier as Token, SettlementMode},
    Hash32,
};
use fc_pcd::pcd::{
    application::Action,
    backend::fri::native::{Packet, Registry},
    native::{Body, Inclusion, Input, OutputNote, Profile, ReferenceLedger, SpendOpening},
};
use std::io::{self, BufRead, Write};

fn word(s: &str) -> Hash32 {
    assert_eq!(s.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}
fn hex(bytes: Hash32) -> String {
    bytes.map(|b| format!("{b:02x}")).concat()
}

fn main() -> Result<(), String> {
    let seals: Vec<_> = include_str!("../../../fixtures/pcd/v2/regtest-seals.txt")
        .lines()
        .map(|s| Token(word(s)))
        .collect();
    let genesis = word("029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327");
    let profile = Profile {
        network: Network::Fixture,
        chain_genesis: genesis,
        asset: [2; 32],
        mode: SettlementMode::IronwoodOpret,
        checkpoint_height: 0,
        checkpoint_block: genesis,
        authority: seals[0],
        cap: 100,
    };
    let opening = |i: usize| SpendOpening::new(seals[i], [(i + 10) as u8; 32]);
    let note =
        |i: usize| OutputNote::new(100, [i as u8; 32], opening(i).owner_seal(&profile).unwrap());
    let g = profile.issue(note(1)).unwrap();
    let pins: Vec<_> = include_str!("../../../fixtures/pcd/v2/regtest-verifiers.txt")
        .lines()
        .map(word)
        .collect();
    let registry = Registry {
        genesis: g,
        mint: pins[0],
        pay: pins[1],
        linked: [pins[2], pins[3]],
    };
    let mut ledger = ReferenceLedger::new(g);
    let mut chain = Vec::new();
    let mut slots = [[(0, Token([0; 32]))]; 3];
    let mut current: Option<(fc_boundary::pcd::v2::NoteClaim, Packet)> = None;
    let mut lines = io::stdin().lock().lines();
    let mut height = 112;
    for (i, slot) in slots.iter_mut().enumerate() {
        let own = opening(i);
        let input = current.as_ref().map(|(claim, _)| Input {
            claim: *claim,
            note: note(i),
            opening: &own,
        });
        let out = note(i + 1);
        let body = Body {
            action: if i == 0 { Action::Mint } else { Action::Pay },
            body_height: height,
            inputs: input.as_slice(),
            outputs: &[out],
        };
        let transition = body.transition_digest(&g).map_err(|e| format!("{e:?}"))?;
        println!(
            "commit {} {} {}",
            hex(g.domain().context.genesis),
            hex(seals[i].0),
            hex(transition)
        );
        io::stdout().flush().unwrap();
        let line = lines
            .next()
            .ok_or("missing inclusion")?
            .map_err(|e| e.to_string())?;
        let values: Vec<_> = line.split_whitespace().collect();
        let [h, block, index, txid, action] = values.as_slice() else {
            return Err("invalid inclusion".into());
        };
        height = h.parse().unwrap();
        slot[0] = (action.parse().unwrap(), seals[i]);
        let tx = Inclusion {
            domain: g.domain(),
            block: word(block),
            height,
            position: index.parse().unwrap(),
            txid: word(txid),
            actions: slot,
            transition,
        };
        let claim = ledger.apply(&body, &tx).map_err(|e| format!("{e:?}"))?[0];
        let start = std::time::Instant::now();
        let proof = match &current {
            None => registry.mint(&body, &tx, &claim)?,
            Some((_, parent)) => registry.pay(parent, &chain, &body, &tx, &claim)?,
        };
        let prove = start.elapsed();
        chain.push(tx);
        let start = std::time::Instant::now();
        registry.verify(&claim, &proof, &chain)?;
        assert!(opening(i + 1).matches(&g, &out, &claim));
        eprintln!(
            "FCQ2 depth={i} height={height} packet={} verifier={} prove_ms={} verify_ms={}",
            proof.package.len(),
            proof.verifier.len(),
            prove.as_millis(),
            start.elapsed().as_millis()
        );
        if let Some(directory) = std::env::var_os("FC_NATIVE_AUDIT") {
            let directory = std::path::Path::new(&directory);
            std::fs::write(
                directory.join(format!("claim-{i}.bin")),
                claim.encode().unwrap(),
            )
            .map_err(|e| e.to_string())?;
            std::fs::write(directory.join(format!("packet-{i}.bin")), &proof.package)
                .map_err(|e| e.to_string())?;
        }
        current = Some((claim, proof));
    }
    Ok(())
}
