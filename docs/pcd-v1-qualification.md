# Revision 4 qualification run A

**Wallet workload passed. The formal baseline is still a candidate.** One execution started from a fresh mint, made 64 cold wallet payments, split W₆₄, advanced the two branches by four and seven spends, merged the exact tips, and cold-restored F to pay G. The verifier profile was FRI `dev_fast` with full claims on the deterministic settlement fixture. The relay ran fresh sandboxed workers. Each stage used the prior stage's credited backup, with byte comparisons at both stage boundaries.

The independent Rust replay reverified all 80 archived output proofs against their locally approved verifier artifacts. It walked the final public settlement feed, removed actual consumed carriers from the live map, and compared the live amount to the 100-unit issuance at every event. The resulting 79-event trace matched the kernel-checked Lean schedule, including the actual relative input event and output slot for each consumed carrier. The replay counted 78 post-mint transitions, 80 outputs, and 79 consumed note outputs, apart from the authority carrier. G held the sole live 100-unit output at height 279.

| Operation | Measured result |
|---|---:|
| Prefix payment finalize p50 / p95 | 0.754 / 1.427 s |
| Split and branch worker peak RSS | 290.9 MiB |
| Merge worker wall time / peak RSS | 1.424 s / 360.2 MiB |
| F payment worker wall time / peak RSS | 0.694 s / 207.1 MiB |
| Encrypted Merge packet / payment to G | 64,229 / 63,557 bytes |

The clean run and replay are recorded under `target/pcd-runs/revision4-qualification/run-a`. Earlier separate PR 4, PR 5 and PR 6 runs exercised interrupted writes, duplicate deliveries, wrong slots and spent-carrier rejection. This run uses `dev_fast`; the separate PQ120 benchmark covered the short cold Merge path.

## Audit evidence and remaining gates

| Check | Verified scope |
|---|---|
| Shared Lean audit | Local checks on the two histories and authenticated settlement imply compatible replay under the common canonical-prefix, carrier-resolution, and asset-binding premises. Zcash unique spending rules out conflicting consumers. Agreeing canonical positions decode to the same record. Lean also checked contiguous coverage and 77 unique events for the unequal pre-Merge fixture. |
| Rust artifact replay | Reverified 80 archived proofs and recompiled all 79 events. All 80 output verifier artifacts still match the approved archived bytes. Each regenerated proof has the same main trace commitment as the corresponding accepted archived proof under that verifier and statement. The catalog of 159 compiled relations and 80 ordered two-child verifier nodes is byte-identical to the previous audit. |
| Rust portable admission | Lean checked all 80 attached 89-word statements against the bytes returned by the successful typed import. The reports bind the statement byte range and proof identity to the approved verifier and preprocessing cap. The Lean model proves exact framing, word count, canonical scalar encoding, and use of the same decoded batch object through the native checks. |
| FRI statement and link audit | The compiled Statement sink uses the selected output slice in each of 79 continuations. The Pair sink uses the left and right child statements in order. Lean checked 7,120 parent-word links against the exported ALU rows. From a common scalar assignment, the wiring lemmas derive the parent input equality and selected output equality for Pay, both Split projections, and Merge. The Pair lemma derives the ordered statement binding from its sink layout. Earlier audits rejected altered witness connections and topology identities. |
| Deployed AIR audit | Matched the Statement equations and WitnessChecks calls for widths 89, 178 and 267, and the baseline ALU Add and BoolCheck equations. Matched all 148 Poseidon2 round equations and 42 tagged sponge and Merkle chaining equations, the five Recompose bus tuples, and the fraction, accumulator and terminal equations for all nine symbolic AIR programs. The checker rejected five changes to these equation and tuple projections. |
| Quotient and trace rows | Lean derives the local and next windows on the two-adic trace domain, including wraparound and the last-row selectors. The domain vanishing polynomial is zero at every trace point. A formal quotient identity gives the zero base and extension roots on the recovered windows. The base-field embedding proof transfers the supported zero roots to the modular Statement and ALU checks. |
| Full-row fixture replay | Plonky3's assertion-enabled prover evaluated the AIR and lookup constraints at each regenerated row in the qualification tables. The replay covers 7,334,712 rows across 954 table instances in 159 distinct relations, with the archived output trace commitments checked against the regenerated proofs. |
| Child FRI openings | Checked 160 ordered recursive child calls and all 4,160 matrix requests against the child artifact, symbolic AIR geometry, and native opening transcript. The Rust replay checked the role of each commitment and the local and next opening points. Lean checked the 1,280 compiled preprocessing pins against the approved binary Merkle caps. The previous opening audit rejected altered matrix widths, circuit pins, and serialized caps. The query audit rechecks the native PCS argument for the accepted archived outputs and for the separate child proofs used in recompilation. Lean checked 320 outer queries across 2,872 fold rows and 640 child queries across 5,448 fold rows against the compiled table heights, including where shorter domains join. Its route theorems give the queried group and slot and the total shift to the terminal group. Under exact lookup balance and unique writers, Lean uses one assignment to recover both ordered child arguments and the public statement. The authenticated-opening theorem binds those recovered values to the approved requests, given the native opening checks on those values. |
| Lookup refinement | The audit evaluated every WitnessChecks multiplicity on the committed preprocessing matrices for all 159 compiled relations. The maximum expanded count on either side was 142,614, below the KoalaBear field characteristic. The Plonky3 debugger reported per-tuple field balance on the regenerated traces. Lean checks that the centered counts represent their field words and that the integer totals bound each tuple. Lean derives the rational sum from the one-term and two-term fraction equations and the terminal checks. Clearing the denominators gives the same numerator used by the exact balance theorem. With its polynomial identity, key separation and unique active writer addresses, the bounded counts identify one witness value at each connected wire. |
| Monetary and settlement witnesses | Lean proves that authenticated history and event paths identify the indexed fact, under binding for the compared calls. The selected slots imply carrier consumption for Pay and Split, for both Merge slot orders, and for Mint’s registered authority outpoint. The checked carrier and amount rows now derive input distinctness, action arity, and input count. With the confirmed transaction and matching typed hash calls, the singleton asset-map equality constructs the model authorization witness from the OP_RETURN in the authenticated fact. The settlement theorem combines it with the checked monetary rows and the remaining canonical ledger links. |
| Independent checker and runtime tests | Replayed 7,265 declarations with all 197 registered theorems present. Reverified all 80 archived output verifiers byte for byte and matched the 79-event Rust and Lean replays. The Rust library tests and encrypted wallet round-trip also passed. |

The regenerated verifier, compiled-link, symbolic AIR, opening, and preprocessing records match the preceding audit byte for byte. The candidate manifest pins the portable admission records, full-row replay, authenticated query geometry, main trace commitments, lookup counts, test logs, and Lean certificate. The shared Lean audit and assertion-enabled replay used an isolated snapshot of the staged source. The original workload archive remains the reference for wallet timing and RSS.

## Acceptance theorem and freeze gate

The conditional Lean theorem [rust_accepted_action_has_settled_trace](../formal/FormalCash/PCD/Backend/FriActionReadout.lean) connects the byte-admission model to a satisfying compiled trace, a single assignment for the two authenticated child arguments, and the local settlement result. It checks Pay's one-parent link, Split's selected output slot, and Merge's ordered Pair link. The ranked decomposition theorem also covers Mint and retains both smaller parent ranks at Merge.

| Premise | Required correspondence |
|---|---|
| Rust import | Prove that Rust’s typed verifier decoder yields the approved Lean artifact pin and that the native batch body decoder agrees with the Lean adapter for arbitrary accepted bytes. The portable frame theorem establishes the exact public prefix and passes its remaining bytes to that decoder. |
| FRI PCS and batch STARK | Connect native acceptance to polynomial columns committed by the proof, the approved field layouts and programs, and the formal quotient and cleared LogUp identities. The separate preprocessing premise supplies the bounded counts and unique writer addresses. |
| Compiled recursive wrapper | Establish the compiler’s ordered wire layout and read both approved child arguments and their role-specific opening checks from the recovered trace. The new wiring lemmas provide the statement equalities once the checked layout and ALU witness values are read. The native child bridge uses the openings with the quotient and terminal equations to establish child acceptance. |
| Compiled monetary leaf | Read the ordered claims, amount rows, carrier slots and authenticated paths from the same compiled trace. The selected output binds its commitment, slot, event ID, history prefix, height, transaction position and event rank. The canonical chain and matching hash calls supply the settlement context. |

The formal freeze for PR 7 remains pending. The archive validates these checks for regenerated fixture witnesses, with matching main trace commitments on all 80 accepted outputs. The arbitrary-proof theorem depends on the Rust import, native proof-system and compiler correspondences above. Those correspondences still need independent justification for the deployed verifier. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Artifact catalog](../fixtures/pcd/v1/qualification-fri-bindings.txt) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

## Pay qualification sequence

1. **Rust import.** Prove semantic correspondence from successful Rust typed import to the Lean result for the same approved verifier, attached statement, and batch body. Keep resource admission separate. The Lean body reader records scalar and container charges, and the metered reader proves refinement to the semantic result. Host allocation and verifier-dependent reconstruction stay in the Rust correspondence work.
2. **Batch acceptance and the proof-system boundary.** The staged Lean verifier now exposes the accepted shape, transcript, PCS request and check, at-zeta check, and lookup terminal check. The binary frontier theorem projects the filled shared layers to a single-path cap check. The next correspondence proof must identify those layers with Rust’s restoration and group walk. `ProofSystemAssumptions` separately states the PCS-to-trace, quotient, and LogUp conclusions required by the adapter. A deployed instance needs the precise MMCS, FRI/PCS, and out-of-domain assumptions those conclusions depend on.
3. **Recursive wrapper.** Use `TraceHandoff` for the pinned public words, committed columns, checked rows, integer lookup bounds, and shared witness assignment. Derive the Pay compiler readout from exported layout metadata. The first Pay layout check already reads the Statement sink and its 89 parent links from the pinned program. Extend the checked layout to cover the role-specific opening coordinates and then apply the same method to Split and Merge.
4. **Monetary and settlement leaf.** Derive Pay settlement facts from the compiled leaf and canonical chain. `facts_to_settled_pay` consumes those facts separately from the compiler readout. The conditional `admitted_pay_has_settled_trace` composes the four layers for Pay. Instantiating it still requires the deployed Rust correspondence, proof-system premises, and concrete wrapper and settlement projections.

Close those Pay premises and qualify the pinned revision 4 artifacts before using Ironwood or FCQ2 changes in this qualification track. The portable artifact and deployed proof-system correspondences remain PR 7 freeze gates.

## Deterministic Pay execution and child evidence

One `BatchExecution` carries the shape, transcript and typed opening request for a fixed pin, public statement and batch. The request contains the commitment openings, quotient domains and preprocessing index. The Lean verifier runs the shape, transcript and request builder once in its full execution. The standalone PCS check projects from the same preparation, and Lean proves that successful verification is equivalent to a valid execution record. Registry provisioning is a distinct input. Binding the decoded verifier to that provisioned pin still requires the reconstruction theorem. [Batch execution and approved artifact interface](../formal/FormalCash/PCD/Backend/FriBatchStages.lean)

The 64-bit Reader source model proves the fixed-width KoalaBear read correspondence to Lean, including the cursor and scalar charge. Component parsers now prove that a successful read preserves an appended suffix, its decoded value and its usage. These primitive and composition lemmas feed the nested reader proof below. An archived Pay prefix check also matched all 89 admitted Statement words and the final cursor at byte 379. The source-model correspondence still needs to be connected to actual Rust execution and host allocation handling. [Reader primitive correspondence](../formal/FormalCash/PCD/Backend/FriRustBatchReader.lean) · [Batch parser](../formal/FormalCash/PCD/Backend/FriPayImport.lean)

The execution-preserving Pay theorem indexes both child executions by the original calls. The monetary readout receives the right child’s actual proof, pin, words and recovered trace through that index. The conclusion retains evidence of which leaf facts were read from that execution. The concrete compiler and canonical settlement projections still supply that readout. [Execution-indexed Pay theorem](../formal/FormalCash/PCD/Backend/FriPayChildExecution.lean)

| Gate | Completion criterion |
|---|---|
| Deterministic import and execution | A successful pinned Rust import yields the same approved verifier, statement, typed batch, transcript, opening request, and successful Lean execution. The Rust source refinement and frontier/group readout remain open. |
| Proof-system assumptions | State the scope of the PCS commitment and opening guarantee, the formal quotient and cleared LogUp conclusions, and the required challenge and key conditions. Apply them to one accepted execution and one committed trace. The current Lean implication remains conditional on those premises. |
| Compiler and settlement | The approved layout supplies both ordered child readouts and the exact monetary child’s trace. The leaf evidence agrees with the externally supplied canonical settlement context. |
| Release freeze | Extend the qualified Pay result to Mint, both Split projections and ordered Merge. Rerun both audits and pin the toolchains, code revisions, artifact and compiler metadata hashes, audit commands, theorem registry and assumption ledger. |

## PR 7 proof obligations

Track deployment premises separately from the theorem count. During development, check the changed Lean modules first, then rerun independent certificate verification and the affected fixture checks against pinned archive evidence. The release freeze still requires a clean qualification run.

| ID | Obligation | Current evidence |
|---|---|---|
| R03 | Connect successful Rust batch execution to the positioned reader model | The first Pay source model composes framing, statement equality, the positioned batch read, and exact consumption. The native Rust execution still needs a mechanically justified link to this model. |
| R04 | Bind the reconstructed first Pay verifier to the approved registry | The source-model import uses the concrete approved pin and descriptor. The native decoder and verifier constructor still need correspondence to this instance. |
| R06 | Relate pinned verifier stages and pruned frontier to the Lean execution | Open. The phase inversion and filled-frontier projection supply the downstream targets. |
| C01 | Check the ordered Pay Statement and parent links | The reusable Lean layout checker proves that accepted metadata supplies the Statement sink and parent-word equations. The first Pay fixture is a client. |
| C03 | Construct the wrapper readout for arbitrary satisfying rows | Open. In particular, establish the exact role-specific opening addresses and native child readouts. |
| C04 / S02 | Construct the monetary readout and its agreement with canonical settlement | Open. The conditional theorem retains the exact verified monetary child through settlement. |
| P01 | Instantiate the deployed proof-system guarantees | Open. Keep the PCS-to-trace, quotient, and LogUp assumptions explicit and separate from implementation correspondence. |

The first Pay key is provisioned from exact approved verifier bytes and the pinned registry. The Lean reader checks its FRI configuration, packing, primitive and nonprimitive table descriptors, Statement schema, trace degrees, preprocessing cap, and matrix routing. The ordered child pins and topology are supplied by the separately pinned registry. A concrete proof of successful reconstruction and a general successful-import lemma replace the abstract reconstruction parameter for this Lean instance. The archive check compares the key against the original wallet verifier and the exported opening and preprocessing metadata. [First Pay verifier binding](../formal/FormalCash/PCD/Backend/FriPayVerifierBinding.lean) · [Pay layout checker](../formal/FormalCash/PCD/Backend/FriPayCompilerLayout.lean)

## Nested batch reader refinement

`read_batch_proof_refines` covers every successful read in the positional source model of the pinned KoalaBear-D4 binary FRI batch codec. The proof composes fixed-width reads, count checks, vector allocation charges, item loops, and option tags through commitments, opened instances, extension coefficients, FRI input and commit-phase openings, pruned Merkle paths, lookup terminals, degree bits, and work witnesses. It identifies the typed result and the exact unread suffix, with the same scalar and container-entry charges. The suffix may be nonempty. [Nested reader and refinement theorem](../formal/FormalCash/PCD/Backend/FriRustBatchReader.lean)

The reference reader is a handwritten model of the pinned Rust code. Its theorem quantifies over successful executions of that model. It accounts for wire limits and abstracts host allocation success. Connecting actual Rust execution to the model remains a deployment correspondence obligation, together with trusted verifier reconstruction and the verification phases after body decoding. [Pinned batch reader](https://github.com/Plonky3/Plonky3-recursion/blob/3a69ba61f713c8400b14eb3d8f0e52caa13512c7/recursion/src/artifact/native/batch.rs#L218)

### First Pay import and suffix

The monetary wallet calls `open_fixture_proof` and `open_proof_words` with the portable artifact and the 89 words packed from the approved claim. `decoded_pay_refines_reader` proves that every successful execution of the first Pay source model reconstructs the registered key, identifies the exact attached statement and batch, and yields the same typed batch and wire charges when the body reader is given an arbitrary following suffix. The positioned read starts 362 bytes into the framed body, at artifact offset 379. Full framed admission requires an empty remainder. `decoded_pay_supplies_checked_import` connects that result to the existing checked import when the verifier succeeds on the same key, words and batch. [Monetary Rust entry point](../crates/fc-pcd/src/pcd/backend/fri/monetary.rs#L566) · [Pay import refinement](../formal/FormalCash/PCD/Backend/FriRustPayImport.lean)

The first Pay fixture check takes the public verifier, expected statement serialized separately from the wallet-approved claim, and a Rust-accepted portable artifact. The fixture comparison exercises the actual Rust importer. The universal theorem still targets the source model. [First Pay import fixture](../formal/Tests/PcdFriRustPayImport.lean)

### Mechanically extracted Reader cursor

The separate cursor check extracts the exact bodies of `Reader::read_bytes` and `Reader::finish` from the pinned upstream source. The extraction retains the Reader fields and abstracts the unused limits value and unrelated error variants. Lean proves that every successful extracted byte read returns the same bytes and advanced cursor as `FriRustBatchReader.readBytes`, and that successful extracted finalization implies an empty unread suffix. The check uses the pinned Charon and Aeneas bundle and its standard library. [Extraction command](../scripts/check_pcd_pay_cursor.py) · [Cursor correspondence](../formal/Extraction/PayCursorRefinement.lean)

```sh
python3 scripts/check_pcd_pay_cursor.py "$p3_recursion_checkout" "$aeneas_distribution"
```

The direct wallet extraction emitted intermediate bodies for `open_fixture_proof`, `open_proof_words`, and `decode_verifier`, with unresolved associated-type constraints. It did not supply executable Lean bodies for the reached upstream typed import and nested batch routines. R03 and R04 still require a checked connection from those Rust routines and the reconstructed verifier to the Lean model. The cursor proof is checked separately from the shared certificate.

### KoalaBear-D4 specialization

Fully monomorphizing from the monetary Pay entry point gives a Charon intermediate representation with no extraction errors. It contains concrete bodies for the typed importer, nested batch, FRI and MMCS readers, and their counted-vector and extension reads. The pinned extraction tools stop at the Lean boundary. Aeneas requires its Charon preset, whose tuple configuration conflicts with full monomorphization. The compatible partial-monomorphization attempt panicked while substituting trait items.

The separate source-slice check now also proves little-endian `u32` reads, KoalaBear reads in canonical-word representation, and a four-coefficient read in basis order. It checks the pinned binary suite and scalar-budget defaults before extraction. The D4 slice uses four consecutive scalar reads in place of the generic `from_basis_coefficients_fn` closure. Lean proves that successful reads of this slice match `FriPayImport.extension`, including the resulting unread suffix and wire charges. It remains necessary to connect the native closure and nested vector, cap and FRI routines to the checked Lean parser. [Specialized extraction](../scripts/check_pcd_pay_cursor.py) · [Refinement proofs](../formal/Extraction/PayCursorRefinement.lean)

For the first archived Pay, the pinned Rust importer re-encoded the 60,728-byte artifact byte for byte. The two Lean readers agreed on every decoded component. When the body was read inside a larger buffer, both left the four following bytes unread and agreed on 15,007 scalar elements and 6,683 container entries. The audit retained the comparison and source hashes. The fixture runner takes a portable Pay artifact as its input.

```sh
(cd formal && lake env lean --run Tests/PcdFriBatchReader.lean "$pay_artifact")
```

### Native reader checks

The standalone extraction check now covers the pinned `read_vec_limited` wire prelude. On the deployed 64-bit target it checks the widened count, the component and global count limits, the checked minimum-byte product, the remaining bytes and the wire container charge. Lean proves that success returns the same count and leaves the same unread suffix as the Lean prelude. Ordered successful element reads of that count produce the same decoded vector and final suffix.

The standalone check also proves the nonempty power-of-two guard used by the pinned Merkle cap and FRI final polynomial. Given the root vector or coefficient vector read with its suffix, Lean derives the full cap read or guarded polynomial read with that suffix. These are source-slice and composition theorems. R03 still requires a mechanical correspondence for the native allocation and element loop, the digest read, and traversal of the remaining nested FRI fields. [Extraction command](../scripts/check_pcd_pay_cursor.py) · [Correspondence theorems](../formal/Extraction/PayCursorRefinement.lean)

A local Charon build kept tuple declarations and skipped operator and index lowering when using the Aeneas preset with full monomorphization. It produced the pinned Pay call graph with `has_errors: false`, and Aeneas accepted the intermediate representation. A tuple smoke test exposed a translation error. Charon retained the `(u32, usize)` return type, while Aeneas emitted `Result Unit`. The full Pay translation also reported unsupported loop control flow and internal type-analysis errors. The audit retains the scratch patch and the two reproducers. The qualification still uses the pinned bundle for the separately checked source-slice proofs.

## Pay decoder, trace readout and upstream proofs

The Pay import reuses the parser consumption discipline from Zhabu-Hydrogen’s PrimeFriWire. The pinned p3-recursion codec uses fixed-width little-endian counts where PrimeFriWire uses postcard varints. The Lean decoder reads typed batch commitments, opened instances, FRI input and fold openings, lookup terminals, degrees, and work witnesses. It checks exact byte consumption and binds the structured batch to the approved key and expected public words in the Lean import model. A runtime cross-check decoded the complete 60,728-byte artifact for the first archived Pay and matched the 89 Rust Statement words and all six table degrees. The audit retained only the comparison report. [Pay import and consumption proof](../formal/FormalCash/PCD/Backend/FriPayImport.lean)

The Pay trace follows SP1-lean’s interaction-bus approach. From the checked local AIR rows and exact bus balance it recovers the two ordered child opening arguments, checks the wrapper’s ALU links, and binds the Statement sink through its active row. The monetary leaf theorem separately derives equality of the input and output amount bytes from the checked links on the leaf’s bus. The compiler still needs to establish these row and bus projections for an arbitrary committed trace. Native child verification and settlement path readout remain premises. [Pay trace proofs](../formal/FormalCash/PCD/Backend/FriPayTrace.lean) · [SP1-lean bus model](https://github.com/succinctlabs/sp1-lean/blob/main/docs/bus-model.md)

The reviewed Plonky3-lean revision is `9ca9e91f` with Plonky3 source at `24c27941`. Formal Cash uses the `0.9.0-rc.2` batch STARK, FRI and Merkle crates built from `fe5e46d7`, with p3-recursion at `3a69ba6`. The following matches are at the level of individual verifier operations and theorem premises. [Plonky3-lean status at the reviewed revision](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/STATUS.md) · [Formal Cash dependency lock](../Cargo.lock)

| Plonky3-lean lemma | Correspondence to the pinned verifier |
|---|---|
| `BatchStark.full_claims` | Matches the construction in `commitments_with_opening_points`. The openings are ordered as optional randomization, main trace, quotient, optional preprocessing, and optional permutation. The preprocessing round starts at index two in this non-hiding suite. Adapting the theorem requires matching quotient domains, AIR next-row flags and the compiled preprocessing metadata. |
| `BatchStark.verify_accepts`, `accepted_height_bound` | The small verifier model matches the stages of the Rust verifier. The Rust height check uses the sum of each AIR’s count weight times its base trace height. The Lean theorem gives the point checks and terminal sum under the supplied PCS and row-check functions. `logup_exact_count` bounds the length of a message list. Connecting either bound to the expanded WitnessChecks weights and the cleared LogUp identity still needs a proof. |
| `BatchStark.full_verify_accepts` | The full model proves acceptance from successful shape, transcript, PCS, at-zeta and terminal checks. The Formal Cash staged model now proves the reverse direction for its abstract phase functions. The remaining steps bind each phase to the pinned Rust verifier and supply the proof-system argument to a satisfying trace. |
| `MerkleTree.mmcs.hax_reshaped.verify_batch.iff_binary`, `reads_binary` and `binding_binary` | These address the binary, single-index `verify_batch` path and match its per-level matrix layout and cap lookup. The pinned FRI PCS calls `verify_multi_batch`, which delegates to `verify_batch_pruned`. The Lean projection now proves the single-path result from the filled binary frontier and accepted cap comparison. Reuse still requires correspondence with the Rust frontier reconstruction and the instantiated Poseidon2 hasher and compressor. FRI folding arity and MMCS tree arity are separate in this comparison. |

## Pay wire budgets and committed lookup counts

The bounded Pay reader follows the pinned Rust field and vector checks. It starts with the resource charges for both copies of the 89-word statement, checks minimum remaining bytes before reading a vector, and records charges for every field scalar and counted vector. The separate metered admission check enforces the totals. The first archived Pay consumed the same 60,728-byte artifact and yielded the same statement and six table degrees. The Lean reader counted 15,007 scalar elements and 6,683 container entries through the batch body. Host allocation charges and verifier-dependent reconstruction after body decoding still need a Rust correspondence proof. [Metered Pay decoder](../formal/FormalCash/PCD/Backend/FriPayImport.lean)

The lookup bound now composes in Lean from per-table budgets on the centered magnitudes of the committed WitnessChecks terms. Both sides of the expanded multiset are bounded by the sum of those table budgets. The native weighted-height check uses declared lookup weights. The committed budget includes the full magnitude of each preprocessed provider count and is checked separately. Across 159 compiled relations and 954 table instances, the replay maximum was 285,228 combined and 142,614 per side. Using this theorem for arbitrary accepted proofs still requires linking the recovered trace terms and unique writers to the approved preprocessing, alongside the cleared LogUp identity. [Committed lookup budget theorem](../formal/FormalCash/PCD/Backend/FriLookupBudget.lean)

## Reproduce

```sh
cargo build --locked --offline --profile iteration -p fc-wallet --features pcd-fri --bin fc-pcd-wallet
worker="${CARGO_TARGET_DIR:-$PWD/target}/iteration/fc-pcd-wallet"
run=target/pcd-runs/revision4-qualification/repeat
python3 scripts/pcd_qualify.py --worker "$worker" --output "$run"
"$worker" audit-qualification "$run" > "$run/rust-replay.txt"
(cd formal && lake --quiet exe pcd_qualification_replay "../$run/rust-replay.txt") > "$run/lean-workload-replay.txt"
python3 scripts/dev.py audit-lean > "$run/lean-audit.txt" 2>&1
python3 scripts/pcd_qualify.py --output "$run" --archive-candidate target/formal_cash_cert.export
```

To audit the pinned archive and regenerate the catalog:

```sh
run="$PWD/target/pcd-runs/revision4-qualification/run-a"
audit="$PWD/target/pcd-runs/revision4-qualification/fri-portable-import-audit"
mkdir -p "$audit"
cargo --config 'profile.iteration.debug-assertions = true' build --locked --offline \
  --verbose --profile iteration -p fc-wallet --features pcd-fri --bin fc-pcd-wallet \
  > "$audit/rust-build.txt" 2>&1
worker="${CARGO_TARGET_DIR:-$PWD/target}/iteration/fc-pcd-wallet"
python3 scripts/dev.py audit-lean > "$audit/lean-audit.txt" 2>&1
cp target/formal_cash_cert.export "$audit/lean-certificate.export"
FC_FRI_DEBUG_LOOKUPS=1 FC_PCD_FRI_RELATION_EXPORT="$audit/export" \
  FC_PCD_FRI_QUERY_EXPORT="$audit/queries" RAYON_NUM_THREADS=4 \
  "$worker" audit-qualification "$run" > "$audit/runtime-replay.txt" 2> "$audit/runtime-diagnostics.txt"
python3 scripts/pcd_fri_bindings.py "$run" "$audit" "$audit/catalog.txt" \
  --links "$audit/links.txt" --air "$audit/air-catalog.txt" --air-index "$audit/air-index.txt" \
  --openings "$audit/opening-pins.txt" --preprocessing-links "$audit/lean-preprocessing-input.txt" \
  --lookup-counts "$audit/lookup-counts.txt" --query-pins "$audit/query-pins.txt" \
  --trace-pins "$audit/trace-pins.txt" --admission-pins "$audit/admission-pins.txt"
(cd formal && lake --quiet exe pcd_qualification_replay "$audit/runtime-replay.txt") \
  > "$audit/lean-workload-replay.txt"
(cd formal && lake --quiet exe pcd_fri_bindings \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/catalog.txt") \
  > "$audit/lean-artifact-bindings.txt"
(cd formal && lake --quiet exe pcd_fri_links \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/links.txt") \
  > "$audit/lean-compiled-links.txt"
(cd formal && lake env lean --run Tests/PcdFriPayWiring.lean "$audit/catalog.txt" "$audit/export") \
  > "$audit/lean-pay-wiring.txt"
(cd formal && lake env lean --run Tests/PcdFriPayVerifier.lean \
  "$run/prefix/fixture/public/v001" "$audit/catalog.txt" "$audit/export") \
  > "$audit/lean-pay-verifier.txt"
(cd formal && lake --quiet exe pcd_fri_statement "$audit/export" "$audit/air-index.txt") \
  > "$audit/lean-symbolic-rows.txt"
(cd formal && lake --quiet exe pcd_fri_openings \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/export" "$audit/queries" --admission) \
  > "$audit/lean-openings.txt"
(cd formal && lake --quiet exe pcd_fri_preprocessing \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/export" "$audit/lean-preprocessing-input.txt") \
  > "$audit/lean-preprocessing.txt"
RAYON_NUM_THREADS=4 cargo test --locked --offline --profile iteration \
  -p fc-pcd -p fc-wallet --features pcd-fri --lib > "$audit/rust-snapshot-tests.txt" 2>&1
RAYON_NUM_THREADS=4 cargo test --locked --offline --profile iteration \
  -p fc-wallet --features pcd-fri --test pcd_roundtrip > "$audit/wallet-snapshot-roundtrip.txt" 2>&1
```
