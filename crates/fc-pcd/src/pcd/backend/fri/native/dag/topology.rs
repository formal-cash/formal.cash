//! Local compilation of recursive verifier identities. The only authorities
//! are the four compiled leaf relations. Wrapper samples supply allocation
//! dimensions only. Their statements and proofs never authorize a payment.
use super::*;
use crate::in_circuit_recursion::FriStarkConfig;
use compose::Topology;
use p3_recursion::artifact::{TypedArtifactVerifier, VerifiedArtifactProof};
use std::{cell::RefCell, collections::VecDeque};

macro_rules! sample {
    ($name:literal) => {
        include_bytes!(concat!(
            "../../../../../../../../fixtures/pcd/v2/topology/",
            $name,
            ".bin"
        ))
    };
}

const MINT: &[u8] = sample!("mint");
const PAY: &[u8] = sample!("pay");
const SPLIT: &[u8] = sample!("split");
const MERGE: &[u8] = sample!("merge");
const PROJECTION: &[u8] = sample!("projection");
const PAIR: &[u8] = sample!("pair");
const MERGED: &[u8] = sample!("merged");

// Local fixture format: u32 LE verifier length, verifier, FCI2 sample.
fn artifact(sample: &[u8]) -> &[u8] {
    let len = u32::from_le_bytes(sample[..4].try_into().unwrap()) as usize;
    &sample[4..4 + len]
}

pub(super) fn mint() -> &'static [u8] {
    artifact(MINT)
}

pub fn profile_binding() -> Hash32 {
    pin(&[
        b"FCQ2-derived-1".as_slice(),
        mint(),
        artifact(PAY),
        artifact(SPLIT),
        artifact(MERGE),
    ]
    .concat())
}

struct Sample {
    authority: TypedArtifactVerifier<FriStarkConfig>,
    verified: VerifiedArtifactProof<FriStarkConfig>,
}

impl Sample {
    fn load(bytes: &[u8], width: usize) -> Result<Self, String> {
        let v = artifact(bytes);
        let package = &bytes[4 + v.len()..];
        let words = package[4..4 + 4 * width]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&x| FriVal::from_u32(u32::from_le_bytes(x)))
            .collect::<Vec<_>>();
        let (authority, verified) = wire::open_continuation(TAG, v, package, &words)?;
        Ok(Self {
            authority,
            verified,
        })
    }
}

type CacheEntry = ((u8, Vec<Hash32>), Vec<Vec<u8>>);

#[derive(Default)]
struct Compiler {
    samples: BTreeMap<(usize, Vec<usize>), Sample>,
    cache: VecDeque<CacheEntry>,
}

impl Compiler {
    fn install(&mut self) -> Result<(), String> {
        if !self.samples.is_empty() {
            return Ok(());
        }
        let mut samples = BTreeMap::new();
        for (bytes, width) in [
            (MINT, 105),
            (PAY, 210),
            (SPLIT, 315),
            (MERGE, 315),
            (PROJECTION, 105),
            (PAIR, 210),
            (MERGED, 105),
        ] {
            let sample = Sample::load(bytes, width)?;
            let degrees = sample
                .authority
                .verifier()
                .relation()
                .trace_degree_bits()
                .to_vec();
            if samples.insert((width, degrees), sample).is_some() {
                return Err("duplicate local sample".into());
            }
        }
        self.samples = samples;
        Ok(())
    }

    fn input<'a>(
        &'a self,
        trusted: &'a TypedArtifactVerifier<FriStarkConfig>,
    ) -> Result<compose::Input<'a>, String> {
        let key = (
            trusted.schema().base_len(),
            trusted.verifier().relation().trace_degree_bits().to_vec(),
        );
        let shape = self
            .samples
            .get(&key)
            .ok_or_else(|| format!("unqualified recursive geometry {key:?}"))?;
        let sample = monetary::imported_input(&shape.authority, &shape.verified)?;
        // Only the local verifier determines the AIRs and pinned preprocessing.
        Ok(compose::Input {
            verifier: trusted.verifier(),
            ..sample
        })
    }

    fn derive(&self, left: &[u8], right: &[u8], op: Topology) -> Result<Vec<u8>, String> {
        let l = wire::decode_verifier(left, prepared::POLICY)?;
        let r = wire::decode_verifier(right, prepared::POLICY)?;
        let out = compose::derive(self.input(&l)?, self.input(&r)?, op)?;
        // Ensure a successor can consume this shape before the wallet signs.
        self.input(&wire::decode_verifier(&out, prepared::POLICY)?)?;
        Ok(out)
    }

    fn outputs(&mut self, action: Action, parents: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, String> {
        let key = (
            action as u8,
            parents.iter().map(|v| pin(v)).collect::<Vec<_>>(),
        );
        if let Some((_, v)) = self.cache.iter().find(|(k, _)| *k == key) {
            return Ok(v.clone());
        }
        self.install()?;
        let results = match (action, parents) {
            (Action::Pay, [p]) => vec![self.derive(p, artifact(PAY), Topology::Pay)?],
            (Action::Split, [p]) => vec![
                self.derive(p, artifact(SPLIT), Topology::Split(0))?,
                self.derive(p, artifact(SPLIT), Topology::Split(1))?,
            ],
            (Action::Merge, [l, r]) => {
                let pair = self.derive(l, r, Topology::Pair)?;
                vec![self.derive(&pair, artifact(MERGE), Topology::Merge)?]
            }
            _ => return Err("invalid recursive topology".into()),
        };
        if self.cache.len() >= Envelope::MAX_NODES {
            self.cache.pop_front();
        }
        self.cache.push_back((key, results.clone()));
        Ok(results)
    }
}

thread_local! {
    static COMPILER: RefCell<Compiler> = RefCell::new(Compiler::default());
}

// The arguments are exclusively derived by the registry, never decoded
// from packet-supplied verifier bytes.
pub(super) fn outputs(action: Action, parents: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, String> {
    COMPILER.with(|compiler| compiler.borrow_mut().outputs(action, parents))
}

#[cfg(test)]
pub(in crate::pcd::backend::fri) fn export_sample<K>(
    cert: &Certified<K>,
    dir: &std::path::Path,
) -> Result<(), String> {
    for (name, bytes) in [
        ("mint", MINT),
        ("pay", PAY),
        ("split", SPLIT),
        ("merge", MERGE),
        ("projection", PROJECTION),
        ("pair", PAIR),
        ("merged", MERGED),
    ] {
        if artifact(bytes) == cert.verifier_bytes {
            let mut data = (cert.verifier_bytes.len() as u32).to_le_bytes().to_vec();
            data.extend(&cert.verifier_bytes);
            data.extend(wire::encode_continuation(
                TAG,
                &cert.claim,
                &cert.proof_bytes,
            )?);
            std::fs::write(dir.join(format!("{name}.bin")), data).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

#[test]
fn reproduce_pinned_graphs() {
    let mut nodes = BTreeMap::from([(pin(mint()), mint().to_vec())]);
    let mut pending = PINS.lines().chain(WORKLOAD.lines()).collect::<Vec<_>>();
    while !pending.is_empty() {
        let n = pending.len();
        pending.retain(|line| {
            let mut row = line.split_whitespace();
            let (action, slot) = match row.next().unwrap() {
                "pay" => (Action::Pay, 0),
                "merge" => (Action::Merge, 0),
                "split0" => (Action::Split, 0),
                "split1" => (Action::Split, 1),
                _ => unreachable!(),
            };
            let mut pins = row
                .map(|v| fc_boundary::decode_hash32_hex(v).unwrap())
                .collect::<Vec<_>>();
            let expected = pins.pop().unwrap();
            let Some(inputs) = pins
                .iter()
                .map(|v| nodes.get(v).cloned())
                .collect::<Option<Vec<_>>>()
            else {
                return true;
            };
            let actual = outputs(action, &inputs).unwrap()[slot].clone();
            assert_eq!(pin(&actual), expected, "{line}");
            nodes.insert(expected, actual);
            false
        });
        assert!(pending.len() < n);
    }
    assert_eq!(nodes.len(), 100);
}

#[test]
fn geometry_closure() {
    // Exercise every input class, including both orders for asymmetric arms.
    let classes = [mint(), artifact(PROJECTION), artifact(MERGED)];
    for p in classes {
        for action in [Action::Pay, Action::Split] {
            outputs(action, &[p.to_vec()]).unwrap();
        }
        for q in &classes[1..] {
            if p != mint() {
                outputs(Action::Merge, &[p.to_vec(), q.to_vec()]).unwrap();
            }
        }
    }
}

#[test]
#[ignore = "compile all Pay identities through the FCW2 depth limit"]
fn full_depth_identities() {
    let mut compiler = Compiler::default();
    let mut parent = mint().to_vec();
    let mut ids = BTreeSet::from([pin(&parent)]);
    let mut shapes = BTreeSet::new();
    use std::fmt::Write;
    let mut rows = String::from(
        "payment_depth,verifier_sha3_256,verifier_bytes,statement_words,trace_degree_bits\n",
    );
    let start = Instant::now();
    for depth in 1..Envelope::MAX_DEPTH {
        parent = compiler
            .outputs(Action::Pay, &[parent])
            .unwrap()
            .pop()
            .unwrap();
        let verifier = wire::decode_verifier(&parent, prepared::POLICY).unwrap();
        let bits = verifier.verifier().relation().trace_degree_bits().to_vec();
        let id = pin(&parent);
        let width = verifier.schema().base_len();
        assert_eq!(width, Claim::WORDS);
        assert_eq!(parent.len(), 459);
        assert_eq!(bits, [9, 8, 15, 13, 14, 2]);
        writeln!(
            rows,
            "{depth},{},{},{width},{}",
            fc_boundary::encode_hex(&id),
            parent.len(),
            bits.iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        )
        .unwrap();
        shapes.insert(bits);
        assert!(ids.insert(id));
    }
    eprintln!(
        "{} identities including Mint, {} Pay shapes, {:?} cold compilation",
        ids.len(),
        shapes.len(),
        start.elapsed()
    );
    if let Some(path) = std::env::var_os("FC_NATIVE_DEPTH_CSV") {
        std::fs::write(path, rows).unwrap();
    }
    assert_eq!(shapes.len(), 1);
    assert_eq!(compiler.cache.len(), Envelope::MAX_DEPTH - 1);
}

#[test]
fn ordered_children_and_slot_are_part_of_the_cache_key() {
    let mut compiler = Compiler::default();
    let slots = compiler.outputs(Action::Split, &[mint().to_vec()]).unwrap();
    assert_ne!(slots[0], slots[1]);
    let forward = compiler.outputs(Action::Merge, &slots).unwrap();
    let mut reversed = slots.clone();
    reversed.reverse();
    assert_ne!(forward, compiler.outputs(Action::Merge, &reversed).unwrap());
    compiler.cache.clear();
    assert_eq!(forward, compiler.outputs(Action::Merge, &slots).unwrap());
    assert!(compiler.outputs(Action::Merge, &slots[..1]).is_err());
}
