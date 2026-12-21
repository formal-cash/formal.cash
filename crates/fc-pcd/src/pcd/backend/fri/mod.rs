//! Experimental FRI counter and PCD v1 monetary fixtures.
mod monetary;
pub mod native;
pub use monetary::{
    audit_fixture_trace_commitment, prepare_cold_merge as prepare_cold_merge_with_statement,
    prove_fixture_event,
    prove_fixture_merge, prove_fixture_split, run_cold_merge as run_cold_merge_with_statement,
    run_cold_monetary_respend as run_cold_monetary_respend_with_statement, run_monetary_fork,
    run_monetary_prefix, run_pay_ab, verify_fixture_proof, ClaimStatement, ColdProfile,
    FixtureProof,
};

mod air_export;
mod compose;
mod constraint_export;
mod leaf;
mod opening_export;
mod path_budget;
pub use path_budget::ExternalIdPacking;
mod prepared;
mod wire;

use std::marker::PhantomData;
use std::path::Path;
use std::time::{Duration, Instant};

use p3_circuit_prover::{batch_stark_prover::PrimitiveTable, BatchStarkProof, CircuitVerifier};
use p3_field::PrimeField32;
use p3_recursion::TrustedPreparedInput;

use crate::in_circuit_recursion::{FriStarkConfig, FriVal};

use compose::Input;
use leaf::Action;

pub fn prepare_cold_merge(reverse: bool, dir: &Path) -> Result<(), String> {
    prepare_cold_merge_with_statement(reverse, dir, ClaimStatement::Full)
}

pub fn run_cold_merge(reverse: bool, tips: &Path, merged: &Path) -> Result<(), String> {
    run_cold_merge_with_statement(reverse, tips, merged, ClaimStatement::Full)
}

pub fn run_cold_monetary_respend(reverse: bool, merged: &Path) -> Result<(), String> {
    run_cold_monetary_respend_with_statement(reverse, merged, ClaimStatement::Full)
}

const WIDTH: usize = 3;
struct Note;
struct Pair;
struct Step;

struct Certified<K> {
    proof: BatchStarkProof<FriStarkConfig>,
    verifier: CircuitVerifier<FriStarkConfig>,
    claim: Vec<FriVal>,
    verifier_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
    preparation: Duration,
    prove_time: Duration,
    verify_time: Duration,
    encode_time: Duration,
    kind: PhantomData<K>,
}

impl<K> Certified<K> {
    fn checked(
        proof: BatchStarkProof<FriStarkConfig>,
        verifier: CircuitVerifier<FriStarkConfig>,
        claim: Vec<FriVal>,
        preparation: Duration,
        prove_time: Duration,
    ) -> Result<Self, String> {
        let start = Instant::now();
        verifier
            .verify(&proof, &claim)
            .map_err(|e| format!("verify proof: {e}"))?;
        let mut value = Self {
            proof,
            verifier,
            claim,
            preparation,
            prove_time,
            verify_time: start.elapsed(),
            encode_time: Duration::ZERO,
            verifier_bytes: Vec::new(),
            proof_bytes: Vec::new(),
            kind: PhantomData,
        };
        wire::export(&mut value)?;
        #[cfg(test)]
        if let Some(dir) = std::env::var_os("FC_NATIVE_SAMPLE_EXPORT") {
            native::dag::topology::export_sample(&value, Path::new(&dir))?;
        }
        Ok(value)
    }

    fn input(&self) -> Input<'_> {
        Input {
            proof: &self.proof,
            verifier: &self.verifier,
            claim: &self.claim,
        }
    }

    fn report(&self, stage: &str, depth: usize) {
        let id = fc_boundary::pure_hash(&self.verifier_bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        let non_primitives = self
            .verifier
            .relation()
            .non_primitives()
            .iter()
            .map(|table| format!("{:?}", table.op_type()))
            .collect::<Vec<_>>();
        let preprocessed_base_bytes: usize = self
            .verifier
            .common_data()
            .preprocessed
            .iter()
            .flat_map(|common| common.instances.iter().flatten())
            .map(|matrix| (1 << matrix.degree_bits) * matrix.width * size_of::<u32>())
            .sum();
        let alu_rows = self.verifier.relation().rows()[PrimitiveTable::Alu];
        println!(
            "stage={stage} depth={depth} claim={:?} tables={} public_width={} degree_bits={:?} alu_rows={alu_rows} npo={non_primitives:?} proof_bytes={} verifier_bytes={} preprocessed_base_bytes={preprocessed_base_bytes} verifier_id={id} prepare_us={} prove_us={} verify_us={} encode_us={} rss_kib={:?}",
            self.claim.iter().map(FriVal::as_canonical_u32).collect::<Vec<_>>(),
            self.verifier.relation().trace_degree_bits().len(), self.claim.len(),
            self.verifier.relation().trace_degree_bits(),
            self.proof_bytes.len(), self.verifier_bytes.len(), self.preparation.as_micros(),
            self.prove_time.as_micros(), self.verify_time.as_micros(), self.encode_time.as_micros(),
            rss_kib(),
        );
    }
}

fn rss_kib() -> Option<u64> {
    let output = std::process::Command::new("ps")
        .args(["-o", "rss=", "-p", &std::process::id().to_string()])
        .output()
        .ok()?;
    std::str::from_utf8(&output.stdout)
        .ok()?
        .trim()
        .parse()
        .ok()
}

// RSS from ps is a sampled process high-water estimate. The external runner also
// records the kernel-reported high-water mark for each invocation.
fn measure_rss<T>(stage: &str, operation: impl FnOnce() -> T) -> T {
    use std::sync::atomic::{AtomicBool, Ordering};

    let finished = AtomicBool::new(false);
    let (result, peak) = std::thread::scope(|scope| {
        let sampler = scope.spawn(|| {
            let mut peak = rss_kib();
            while !finished.load(Ordering::Relaxed) {
                std::thread::park_timeout(Duration::from_millis(10));
                peak = peak.max(rss_kib());
            }
            peak
        });
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation));
        finished.store(true, Ordering::Relaxed);
        sampler.thread().unpark();
        (result, sampler.join().expect("RSS sampler panicked"))
    });
    println!("stage={stage} sampled_peak_rss_kib={peak:?}");
    match result {
        Ok(value) => value,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

fn step(
    parent: [u32; WIDTH],
    output: [u32; WIDTH],
    action: Action,
) -> Result<Certified<Step>, String> {
    leaf::prove_step(action, &[parent, output].concat())
}

fn handoff(
    note: &Certified<Note>,
    before: [u32; WIDTH],
    after: [u32; WIDTH],
    action: Action,
    stage: &str,
    depth: usize,
) -> Result<Certified<Note>, String> {
    let wire = wire::encode_note(note)?;
    let start = Instant::now();
    let (authority, restored) = wire::open_note(&note.verifier_bytes, &wire, before)?;
    println!(
        "stage={stage}-parent depth={depth} wire_bytes={} import_us={}",
        wire.len(),
        start.elapsed().as_micros()
    );
    let TrustedPreparedInput::BatchStark { proof, statement } = restored.as_input() else {
        return Err("expected imported batch proof".into());
    };
    let step = step(before, after, action)?;
    let result = compose::advance(
        Input {
            proof,
            verifier: authority.verifier(),
            claim: statement,
        },
        &step,
    )?;
    result.report(stage, depth);
    Ok(result)
}

fn check_note(note: &Certified<Note>, expected: [u32; WIDTH]) -> Result<(), String> {
    wire::open_note(&note.verifier_bytes, &wire::encode_note(note)?, expected)?;
    Ok(())
}

/// Run the linear fixture, with each hop importing its predecessor from its serialized proof.
pub fn run_linear(layers: u32) -> Result<(), String> {
    if !(1..=64).contains(&layers) {
        return Err("expected 1–64 recursive layers".into());
    }
    let mut note = leaf::prove_note()?;
    note.report("mint", 0);
    for counter in 1..=layers {
        note = handoff(
            &note,
            [0, 100, counter - 1],
            [0, 100, counter],
            Action::Pay,
            "linear",
            counter as usize,
        )
        .map_err(|e| format!("linear layer {counter}: {e}"))?;
    }
    check_note(&note, [0, 100, layers])?;
    println!("linear verified {layers} recursive layers");
    Ok(())
}

/// Build the short fork, join it in two recursive stages, and start a clean re-spend worker.
pub fn run_fork(output: &Path, worker: &Path) -> Result<(), String> {
    std::fs::create_dir_all(output).map_err(|e| e.to_string())?;
    let base = leaf::prove_note()?;
    base.report("mint", 0);
    let left_zero = handoff(
        &base,
        [0, 100, 0],
        [1, 60, 0],
        Action::SplitLeft,
        "split-left",
        1,
    )?;
    let right_zero = handoff(
        &base,
        [0, 100, 0],
        [2, 40, 0],
        Action::SplitRight,
        "split-right",
        1,
    )?;
    drop(base);
    let left = handoff(&left_zero, [1, 60, 0], [1, 60, 1], Action::Pay, "left", 2)?;
    drop(left_zero);
    let right_one = handoff(&right_zero, [2, 40, 0], [2, 40, 1], Action::Pay, "right", 2)?;
    drop(right_zero);
    let right = handoff(&right_one, [2, 40, 1], [2, 40, 2], Action::Pay, "right", 3)?;
    drop(right_one);

    let start = Instant::now();
    let merged = measure_rss("merge-total", || {
        let pair = measure_rss("pair", || compose::pair(&left, &right))?;
        pair.report("pair", 4);
        let merge_step = leaf::prove_step(Action::Merge, &[1, 60, 1, 2, 40, 2, 3, 100, 3])?;
        merge_step.report("merge-step", 0);
        let merged = measure_rss("merge", || compose::merge(&pair, &merge_step))?;
        merged.report("merge", 5);
        Ok::<_, String>(merged)
    })?;
    println!(
        "stage=merge-total elapsed_us={}",
        start.elapsed().as_micros()
    );
    drop((left, right));

    let backup = output.join("merged.note");
    let public_verifier = output.join("merged.verifier");
    std::fs::write(&backup, wire::encode_note(&merged)?).map_err(|e| e.to_string())?;
    std::fs::write(&public_verifier, &merged.verifier_bytes).map_err(|e| e.to_string())?;
    drop(merged);
    let status = std::process::Command::new(worker)
        .arg("respend")
        .arg(&public_verifier)
        .arg(&backup)
        .status()
        .map_err(|e| e.to_string())?;
    if !status.success() {
        return Err(format!("cold re-spend worker exited with {status}"));
    }
    Ok(())
}

/// Re-spend with the current note and a separately supplied public verifier.
pub fn run_respend(public_verifier: &Path, backup: &Path) -> Result<(), String> {
    measure_rss("cold-respend", || respend(public_verifier, backup))
}

fn respend(public_verifier: &Path, backup: &Path) -> Result<(), String> {
    let before = [3, 100, 3];
    let after = [3, 100, 4];
    let start = Instant::now();
    let verifier_bytes = std::fs::read(public_verifier).map_err(|e| e.to_string())?;
    let bytes = std::fs::read(backup).map_err(|e| e.to_string())?;
    let (authority, restored) = wire::open_note(&verifier_bytes, &bytes, before)?;
    println!(
        "stage=cold-restore wire_bytes={} import_us={}",
        bytes.len(),
        start.elapsed().as_micros()
    );
    let TrustedPreparedInput::BatchStark { proof, statement } = restored.as_input() else {
        return Err("expected imported merged proof".into());
    };
    let step = step(before, after, Action::Pay)?;
    let result = compose::advance(
        Input {
            proof,
            verifier: authority.verifier(),
            claim: statement,
        },
        &step,
    )?;
    check_note(&result, after)?;
    result.report("cold-respend", 6);
    Ok(())
}

/// Measure the fixed-depth path compression kernel.
pub fn run_path_budget() -> Result<(), String> {
    path_budget::run()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fri_spike_rejects_discontinuous_parent_and_changed_claim() {
        let root = leaf::prove_note().unwrap();
        let step = step([0, 100, 1], [0, 100, 2], Action::Pay).unwrap();
        let result = compose::advance(root.input(), &step);
        assert!(matches!(result, Err(error) if error.starts_with("run linked circuit:")));
        let mut envelope = wire::encode_note(&root).unwrap();
        assert!(wire::open_note(&root.verifier_bytes, &envelope, [0, 100, 0]).is_ok());
        envelope[12] = 1;
        assert!(wire::open_note(&root.verifier_bytes, &envelope, [0, 100, 1]).is_err());
    }

    #[test]
    fn fri_spike_pair_cannot_import_as_note() {
        let root = leaf::prove_note().unwrap();
        let left_step = step([0, 100, 0], [1, 60, 0], Action::SplitLeft).unwrap();
        let right_step = step([0, 100, 0], [2, 40, 0], Action::SplitRight).unwrap();
        let left = compose::advance(root.input(), &left_step).unwrap();
        let right = compose::advance(root.input(), &right_step).unwrap();
        assert!(compose::pair(&right, &left).is_err());
        assert!(compose::pair(&left, &left).is_err());
        let pair = compose::pair(&left, &right).unwrap();

        let mut envelope = wire::encode_note(&left).unwrap();
        envelope.truncate(envelope.len() - left.proof_bytes.len());
        envelope.extend(&pair.proof_bytes);
        assert!(wire::open_note(&pair.verifier_bytes, &envelope, [1, 60, 0]).is_err());
        assert!(wire::open_note(&left.verifier_bytes, &envelope, [1, 60, 0]).is_err());
    }
}
