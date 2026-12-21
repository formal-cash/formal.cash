/-
  FormalCash/CertExport.lean

  Phase 6.4: Dependency-free Lean 4 `Environment` exporter (`lake exe cert_export`)
  emitting `nanoda_lib` 3.1.0 NDJSON certificates for all audited Phase 1 + Phase 6
  `FormalCash` headline theorems and their transitive dependencies (zero external
  `lean4export` binary required; `import Lean` kept isolated here and NOT in `FormalCash`).
-/

import Lean
import FormalCash

namespace FormalCash.CertExport

open Lean

/-! ### Fast O(1) DAG Caching + Exact Structural Key Deduplication -/

/-- Exact `Expr` wrapper using Lean's native C++ `Expr.hash` and `Expr.equal`
    (preserves binder names & styles, O(1) on pointer-identical DAG nodes). -/
private structure ExactExpr where
  expr : Expr

instance : Hashable ExactExpr where
  hash e := e.expr.hash

instance : BEq ExactExpr where
  beq a b := Expr.equal a.expr b.expr

/-- Flat key after `mdata` stripping and child interning, preventing any duplicate `ie` lines. -/
private inductive ExprKey where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (n : Nat) (ls : List Nat)
  | app (f a : Nat)
  | lam (n t b : Nat) (bi : UInt8)
  | forallE (n t b : Nat) (bi : UInt8)
  | letE (n t v b : Nat) (nd : Bool)
  | natLit (v : Nat)
  | strLit (s : String)
  | proj (n i s : Nat)
  deriving BEq, Hashable

private def binderInfoCode : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-! ### JSON Formatting Utilities -/

private def hexChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      let code := c.toNat
      if code < 32 then
        out := out ++ "\\u00" ++ String.ofList [hexChar (code / 16), hexChar (code % 16)]
      else
        out := out.push c
  return out.push '"'

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def binderInfoJson : BinderInfo → String
  | .default => "\"default\""
  | .implicit => "\"implicit\""
  | .strictImplicit => "\"strictImplicit\""
  | .instImplicit => "\"instImplicit\""

private def hintJson : ReducibilityHints → String
  | .opaque => "\"opaque\""
  | .abbrev => "\"abbrev\""
  | .regular n => "{\"regular\":" ++ toString n ++ "}"

private def safetyJson : DefinitionSafety → String
  | .safe => "\"safe\""
  | .unsafe => "\"unsafe\""
  | .partial => "\"partial\""

private def quotKindJson : QuotKind → String
  | .type => "\"type\""
  | .ctor => "\"ctor\""
  | .lift => "\"lift\""
  | .ind => "\"ind\""

/-! ### Stateful NDJSON Emitter (`nanoda_lib` 3.1.0 wire format) -/

private structure ExportState where
  env : Environment
  recMap : NameMap (List RecursorVal)
  names : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity 4096
  nextName : Nat := 1
  levels : Std.HashMap Level Nat := Std.HashMap.emptyWithCapacity 512
  nextLevel : Nat := 1
  rawExprs : Std.HashMap ExactExpr Nat := Std.HashMap.emptyWithCapacity 32768
  exprKeys : Std.HashMap ExprKey Nat := Std.HashMap.emptyWithCapacity 32768
  nextExpr : Nat := 0
  visited : NameHashSet := {}
  lines : Array String := #[]

private abbrev ExportM := StateT ExportState IO

private def emit (line : String) : ExportM Unit :=
  modify fun st => { st with lines := st.lines.push line }

private partial def internName (n : Name) : ExportM Nat := do
  if n.isAnonymous then return 0
  let st ← get
  if let some idx := st.names[n]? then
    return idx
  match n with
  | .anonymous => return 0
  | .str pre s =>
    let pIdx ← internName pre
    let idx := (← get).nextName
    modify fun st => { st with names := st.names.insert n idx, nextName := idx + 1 }
    emit s!"\{\"in\":{idx},\"str\":\{\"pre\":{pIdx},\"str\":{jsonEscape s}}}"
    return idx
  | .num pre i =>
    let pIdx ← internName pre
    let idx := (← get).nextName
    modify fun st => { st with names := st.names.insert n idx, nextName := idx + 1 }
    emit s!"\{\"in\":{idx},\"num\":\{\"pre\":{pIdx},\"i\":{i}}}"
    return idx

private partial def internLevel (l : Level) : ExportM Nat := do
  if l.isZero then return 0
  let st ← get
  if let some idx := st.levels[l]? then
    return idx
  let line ← match l with
    | .zero => return 0
    | .succ p =>
      let pIdx ← internLevel p
      pure fun idx => s!"\{\"il\":{idx},\"succ\":{pIdx}}"
    | .max a b =>
      let aIdx ← internLevel a
      let bIdx ← internLevel b
      pure fun idx => s!"\{\"il\":{idx},\"max\":[{aIdx},{bIdx}]}"
    | .imax a b =>
      let aIdx ← internLevel a
      let bIdx ← internLevel b
      pure fun idx => s!"\{\"il\":{idx},\"imax\":[{aIdx},{bIdx}]}"
    | .param n =>
      let nIdx ← internName n
      pure fun idx => s!"\{\"il\":{idx},\"param\":{nIdx}}"
    | .mvar n =>
      throw <| IO.userError s!"Cannot export universe metavariable {n.name}"
  let idx := (← get).nextLevel
  modify fun st => { st with levels := st.levels.insert l idx, nextLevel := idx + 1 }
  emit (line idx)
  return idx

private partial def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

private partial def internExpr (raw : Expr) : ExportM Nat := do
  let rawKey : ExactExpr := ⟨raw⟩
  if let some idx := (← get).rawExprs[rawKey]? then
    return idx
  let e := stripMData raw
  let (ekey, mkLine) : ExprKey × (Nat → String) ← match e with
    | .bvar i => pure (.bvar i, fun idx => s!"\{\"ie\":{idx},\"bvar\":{i}}")
    | .sort l =>
      let lIdx ← internLevel l
      pure (.sort lIdx, fun idx => s!"\{\"ie\":{idx},\"sort\":{lIdx}}")
    | .const n ls =>
      let nIdx ← internName n
      let lIdxs ← ls.mapM internLevel
      pure (.const nIdx lIdxs,
        fun idx => s!"\{\"ie\":{idx},\"const\":\{\"name\":{nIdx},\"us\":{jsonNatList lIdxs}}}")
    | .app f a =>
      let fIdx ← internExpr f
      let aIdx ← internExpr a
      pure (.app fIdx aIdx, fun idx => s!"\{\"ie\":{idx},\"app\":\{\"fn\":{fIdx},\"arg\":{aIdx}}}")
    | .lam n ty body bi =>
      let nIdx ← internName n
      let tIdx ← internExpr ty
      let bIdx ← internExpr body
      pure (.lam nIdx tIdx bIdx (binderInfoCode bi), fun idx =>
        s!"\{\"ie\":{idx},\"lam\":\{\"name\":{nIdx},\"type\":{tIdx},\"body\":{bIdx},\"binderInfo\":{binderInfoJson bi}}}")
    | .forallE n ty body bi =>
      let nIdx ← internName n
      let tIdx ← internExpr ty
      let bIdx ← internExpr body
      pure (.forallE nIdx tIdx bIdx (binderInfoCode bi), fun idx =>
        s!"\{\"ie\":{idx},\"forallE\":\{\"name\":{nIdx},\"type\":{tIdx},\"body\":{bIdx},\"binderInfo\":{binderInfoJson bi}}}")
    | .letE n ty val body nd =>
      let nIdx ← internName n
      let tIdx ← internExpr ty
      let vIdx ← internExpr val
      let bIdx ← internExpr body
      let ndStr := if nd then "true" else "false"
      pure (.letE nIdx tIdx vIdx bIdx nd, fun idx =>
        s!"\{\"ie\":{idx},\"letE\":\{\"name\":{nIdx},\"type\":{tIdx},\"value\":{vIdx},\"body\":{bIdx},\"nondep\":{ndStr}}}")
    | .lit (.natVal v) =>
      pure (.natLit v, fun idx => s!"\{\"ie\":{idx},\"natVal\":{jsonEscape (toString v)}}")
    | .lit (.strVal s) =>
      pure (.strLit s, fun idx => s!"\{\"ie\":{idx},\"strVal\":{jsonEscape s}}")
    | .proj n i s =>
      let nIdx ← internName n
      let sIdx ← internExpr s
      pure (.proj nIdx i sIdx,
        fun idx => s!"\{\"ie\":{idx},\"proj\":\{\"typeName\":{nIdx},\"idx\":{i},\"struct\":{sIdx}}}")
    | .fvar id => throw <| IO.userError s!"Cannot export free variable {id.name}"
    | .mvar id => throw <| IO.userError s!"Cannot export metavariable {id.name}"
    | .mdata _ _ => throw <| IO.userError "unreachable mdata after stripMData"
  if let some idx := (← get).exprKeys[ekey]? then
    modify fun st => { st with rawExprs := st.rawExprs.insert rawKey idx }
    return idx
  let idx := (← get).nextExpr
  modify fun st =>
    { st with
      rawExprs := st.rawExprs.insert rawKey idx
      exprKeys := st.exprKeys.insert ekey idx
      nextExpr := idx + 1 }
  emit (mkLine idx)
  return idx

/-! ### Declaration Topological DFS & Mutual Inductive Block Handling -/

private def internUparams (ps : List Name) : ExportM (List Nat) :=
  ps.mapM fun p => do
    let nIdx ← internName p
    let _ ← internLevel (.param p)
    return nIdx

private def collectExprConsts (e : Expr) : Array Name := Id.run do
  let mut acc : Array Name := #[]
  let mut seen : NameHashSet := {}
  for c in e.getUsedConstants do
    if !seen.contains c then
      seen := seen.insert c
      acc := acc.push c
  return acc

private def emitInductiveBlock (allNames : List Name) : ExportM (List Name × String) := do
  let st ← get
  let mut indVals : Array InductiveVal := #[]
  let mut ctorVals : Array ConstructorVal := #[]
  let mut memberSet : NameHashSet := {}
  for indName in allNames do
    memberSet := memberSet.insert indName
    let some (.inductInfo iv) := st.env.find? indName
      | throw <| IO.userError s!"Missing InductiveVal for {indName}"
    indVals := indVals.push iv
    for cName in iv.ctors do
      memberSet := memberSet.insert cName
      let some (.ctorInfo cv) := st.env.find? cName
        | throw <| IO.userError s!"Missing ConstructorVal for {cName}"
      ctorVals := ctorVals.push cv
  let rep := allNames.head!
  let recs := (st.recMap.find? rep).getD []
  for rv in recs do
    memberSet := memberSet.insert rv.name
  -- Mark all members visited before checking dependencies
  modify fun s =>
    let v := memberSet.fold (fun acc nm => acc.insert nm) s.visited
    { s with visited := v }
  let mut extDeps : Array Name := #[]
  for iv in indVals do
    for c in collectExprConsts iv.type do
      if !memberSet.contains c then extDeps := extDeps.push c
  for cv in ctorVals do
    for c in collectExprConsts cv.type do
      if !memberSet.contains c then extDeps := extDeps.push c
  for rv in recs do
    for c in collectExprConsts rv.type do
      if !memberSet.contains c then extDeps := extDeps.push c
    for rule in rv.rules do
      for c in collectExprConsts rule.rhs do
        if !memberSet.contains c then extDeps := extDeps.push c
  return (extDeps.toList, "")

private def serializeInductiveBlock (allNames : List Name) : ExportM String := do
  let st ← get
  let mut typesJson : Array String := #[]
  let mut ctorsJson : Array String := #[]
  let mut recsJson : Array String := #[]
  for indName in allNames do
    let some (.inductInfo iv) := st.env.find? indName
      | throw <| IO.userError s!"Missing InductiveVal {indName}"
    let nm ← internName iv.name
    let ups ← internUparams iv.levelParams
    let ty ← internExpr iv.type
    let allIds ← iv.all.mapM internName
    let ctorIds ← iv.ctors.mapM internName
    typesJson := typesJson.push
      s!"\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"all\":{jsonNatList allIds},\"ctors\":{jsonNatList ctorIds},\"isRec\":{iv.isRec},\"isReflexive\":{iv.isReflexive},\"numIndices\":{iv.numIndices},\"numNested\":{iv.numNested},\"numParams\":{iv.numParams},\"isUnsafe\":{iv.isUnsafe}}"
    for cName in iv.ctors do
      let some (.ctorInfo cv) := st.env.find? cName
        | throw <| IO.userError s!"Missing ConstructorVal {cName}"
      let cnm ← internName cv.name
      let cups ← internUparams cv.levelParams
      let cty ← internExpr cv.type
      let indId ← internName cv.induct
      ctorsJson := ctorsJson.push
        s!"\{\"name\":{cnm},\"levelParams\":{jsonNatList cups},\"type\":{cty},\"isUnsafe\":{cv.isUnsafe},\"cidx\":{cv.cidx},\"numParams\":{cv.numParams},\"numFields\":{cv.numFields},\"induct\":{indId}}"
  let recs := (st.recMap.find? allNames.head!).getD []
  for rv in recs do
    let rnm ← internName rv.name
    let rups ← internUparams rv.levelParams
    let rty ← internExpr rv.type
    let allIds ← rv.all.mapM internName
    let mut rulesJson : Array String := #[]
    for rule in rv.rules do
      let cId ← internName rule.ctor
      let rhsId ← internExpr rule.rhs
      rulesJson := rulesJson.push s!"\{\"ctor\":{cId},\"nfields\":{rule.nfields},\"rhs\":{rhsId}}"
    let rulesArr := "[" ++ String.intercalate "," rulesJson.toList ++ "]"
    recsJson := recsJson.push
      s!"\{\"name\":{rnm},\"levelParams\":{jsonNatList rups},\"type\":{rty},\"isUnsafe\":{rv.isUnsafe},\"numParams\":{rv.numParams},\"numIndices\":{rv.numIndices},\"numMotives\":{rv.numMotives},\"numMinors\":{rv.numMinors},\"rules\":{rulesArr},\"all\":{jsonNatList allIds},\"k\":{rv.k}}"
  let ts := "[" ++ String.intercalate "," typesJson.toList ++ "]"
  let cs := "[" ++ String.intercalate "," ctorsJson.toList ++ "]"
  let rs := "[" ++ String.intercalate "," recsJson.toList ++ "]"
  return s!"\{\"inductive\":\{\"types\":{ts},\"ctors\":{cs},\"recs\":{rs}}}"

private partial def visitConst (n : Name) : ExportM Unit := do
  if (← get).visited.contains n then return
  let some ci := (← get).env.find? n
    | throw <| IO.userError s!"Declaration not found in environment: {n}"
  match ci with
  | .inductInfo iv =>
    let (extDeps, _) ← emitInductiveBlock iv.all
    for d in extDeps do visitConst d
    emit (← serializeInductiveBlock iv.all)
  | .ctorInfo cv =>
    let some (.inductInfo iv) := (← get).env.find? cv.induct
      | throw <| IO.userError s!"Missing parent inductive {cv.induct}"
    let (extDeps, _) ← emitInductiveBlock iv.all
    for d in extDeps do visitConst d
    emit (← serializeInductiveBlock iv.all)
  | .recInfo rv =>
    let (extDeps, _) ← emitInductiveBlock rv.all
    for d in extDeps do visitConst d
    emit (← serializeInductiveBlock rv.all)
  | .quotInfo qv =>
    modify fun s => { s with visited := s.visited.insert n }
    visitConst ``Eq
    if qv.name != ``Quot then
      visitConst ``Quot
    if qv.name == ``Quot.lift || qv.name == ``Quot.ind then
      visitConst ``Quot.mk
    for d in collectExprConsts qv.type do visitConst d
    let nm ← internName qv.name
    let ups ← internUparams qv.levelParams
    let ty ← internExpr qv.type
    emit s!"\{\"quot\":\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"kind\":{quotKindJson qv.kind}}}"
  | .axiomInfo av =>
    modify fun s => { s with visited := s.visited.insert n }
    for d in collectExprConsts av.type do visitConst d
    let nm ← internName av.name
    let ups ← internUparams av.levelParams
    let ty ← internExpr av.type
    emit s!"\{\"axiom\":\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"isUnsafe\":{av.isUnsafe}}}"
  | .defnInfo dv =>
    modify fun s => { s with visited := s.visited.insert n }
    for d in collectExprConsts dv.type do visitConst d
    for d in collectExprConsts dv.value do visitConst d
    let nm ← internName dv.name
    let ups ← internUparams dv.levelParams
    let ty ← internExpr dv.type
    let val ← internExpr dv.value
    emit s!"\{\"def\":\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"value\":{val},\"hints\":{hintJson dv.hints},\"safety\":{safetyJson dv.safety}}}"
  | .thmInfo tv =>
    modify fun s => { s with visited := s.visited.insert n }
    for d in collectExprConsts tv.type do visitConst d
    for d in collectExprConsts tv.value do visitConst d
    let nm ← internName tv.name
    let ups ← internUparams tv.levelParams
    let ty ← internExpr tv.type
    let val ← internExpr tv.value
    emit s!"\{\"thm\":\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"value\":{val}}}"
  | .opaqueInfo ov =>
    modify fun s => { s with visited := s.visited.insert n }
    for d in collectExprConsts ov.type do visitConst d
    for d in collectExprConsts ov.value do visitConst d
    let nm ← internName ov.name
    let ups ← internUparams ov.levelParams
    let ty ← internExpr ov.type
    let val ← internExpr ov.value
    emit s!"\{\"opaque\":\{\"name\":{nm},\"levelParams\":{jsonNatList ups},\"type\":{ty},\"value\":{val},\"isUnsafe\":{ov.isUnsafe}}}"

private def buildRecMap (env : Environment) : NameMap (List RecursorVal) :=
  env.constants.fold (init := {}) fun acc _ ci =>
    match ci with
    | .recInfo rv =>
      match rv.all.head? with
      | some rep =>
        let prev := (acc.find? rep).getD []
        acc.insert rep (rv :: prev)
      | none => acc
    | _ => acc

def pcdSharedTargets : List Name :=
  [ `FormalCash.PCD.IndexFaithful.unique_spend
  , `FormalCash.PCD.IndexFaithful.unique_asset_digest_of_shared_carrier
  , `FormalCash.PCD.Qualification.pair_elim
  , `FormalCash.PCD.Qualification.pair_no_ledger_effect
  , `FormalCash.PCD.Qualification.apply_preserves_supply
  , `FormalCash.PCD.Qualification.apply_preserves_untouched_output
  , `FormalCash.PCD.Qualification.apply_rejects_event_replay
  , `FormalCash.PCD.Qualification.qualification_schedule_replays
  , `FormalCash.PCD.Qualification.qualification_before_merge
  , `FormalCash.PCD.Qualification.unique_asset_event_of_shared_carrier
  , `FormalCash.PCD.Qualification.apply_live_exactly
  , `FormalCash.PCD.Qualification.apply_removes_earlier_input
  , `FormalCash.PCD.Qualification.apply_output_live
  , `FormalCash.PCD.Qualification.accepted_has_provenance
  , `FormalCash.PCD.CanonicalReplay.compatible_branches_replay
  , `FormalCash.PCD.CanonicalReplay.compatible_union_comm
  , `FormalCash.PCD.CanonicalReplay.shared_record_counted_once
  , `FormalCash.PCD.CanonicalReplay.qualification_branch_union
  , `FormalCash.PCD.CanonicalReplay.qualification_branch_coverage
  , `FormalCash.PCD.AuthenticatedReplay.settled_position_agrees
  , `FormalCash.PCD.AuthenticatedReplay.settled_shared_input_agrees
  , `FormalCash.PCD.AuthenticatedReplay.fce1_agreement
  , `FormalCash.PCD.AuthenticatedReplay.compatible_of_agreement
  , `FormalCash.PCD.NativeSettlement.observed_member
  , `FormalCash.PCD.NativeSettlement.same_effect
  , `FormalCash.PCD.NativeSettlement.unique_mint
  , `FormalCash.PCD.NativeSettlement.native_agreement
  , `FormalCash.PCD.NativeSettlement.shared_token
  , `FormalCash.PCD.NativeSettlement.fixed_opening
  , `FormalCash.PCD.NativeSettlement.linked_parent
  , `FormalCash.PCD.NativeSettlement.settled_extends
  , `FormalCash.PCD.ReceiptReplay.ordered_lineage
  , `FormalCash.PCD.ReceiptReplay.exact_coverage
  , `FormalCash.PCD.ReceiptReplay.stable_reference
  , `FormalCash.PCD.ReceiptReplay.sparse_order
  , `FormalCash.PCD.FriNative.canonical_decode
  , `FormalCash.PCD.FriNative.receipt_to_local
  , `FormalCash.PCD.FriNative.lineage_settles
  , `FormalCash.PCD.FriNative.accepted_settles
  , `FormalCash.PCD.FriNative.replay_extension
  , `FormalCash.PCD.FriNative.replay_closed_union
  , `FormalCash.PCD.FriNative.ordered_pair_links
  , `FormalCash.PCD.FriNative.merge_distinct
  , `FormalCash.PCD.FriNative.derived_artifacts
  , `FormalCash.PCD.FriNative.lineage_artifact
  , `FormalCash.PCD.FriNative.indexed_replay
  , `FormalCash.PCD.FriNative.cached_receipt
  , `FormalCash.PCD.ClaimV2.claim_length
  , `FormalCash.PCD.ClaimV2.claim_injective
  , `FormalCash.PCD.ClaimV2.words_length
  , `FormalCash.PCD.ClaimV2.words_injective
  , `FormalCash.PCD.AuthenticatedReplay.authenticated_histories_compatible
  , `FormalCash.PCD.AuthenticatedReplay.authenticated_histories_replay
  ]

def pcdFriTargets : List Name :=
  [ `FormalCash.PCD.Fri.unpack_pack_words
  , `FormalCash.PCD.Fri.accepts_binds_statement
  , `FormalCash.PCD.Fri.fri_accepted_has_provenance
  , `FormalCash.PCD.Fri.checked_artifact_edge_decreases
  , `FormalCash.PCD.Fri.checked_artifact_leaf_rank
  , `FormalCash.PCD.Fri.checked_artifact_binds_statement
  , `FormalCash.PCD.FriLinks.compiled_link_equal
  , `FormalCash.PCD.FriLinks.compiled_link_statement
  , `FormalCash.PCD.FriLinks.statement_active_binds_witness
  , `FormalCash.PCD.FriAmounts.monetary_sum_conserves
  , `FormalCash.PCD.FriDecomposition.registered_child_decreases
  , `FormalCash.PCD.FriDecomposition.local_decomposition_of_refined_trace
  , `FormalCash.PCD.FriClaimWire.full_claim_length
  , `FormalCash.PCD.FriClaimWire.canonical_claim_words_injective
  , `FormalCash.PCD.FriWrappers.pair_words_refine
  , `FormalCash.PCD.FriWrappers.mint_words_refine
  , `FormalCash.PCD.FriWrappers.pay_words_refine
  , `FormalCash.PCD.FriWrappers.split_words_refine
  , `FormalCash.PCD.FriWrappers.merge_words_refine
  , `FormalCash.PCD.FriStatement.checked_statement_air_matches
  , `FormalCash.PCD.FriStatement.checked_statement_air_binds
  , `FormalCash.PCD.FriStatement.checked_alu_add
  , `FormalCash.PCD.FriStatement.checked_alu_bool
  , `FormalCash.PCD.FriAmounts.monetary_byte_range
  , `FormalCash.PCD.FriAmounts.monetary_opening_positive
  , `FormalCash.PCD.FriSettlement.extracted_path_refines
  , `FormalCash.PCD.FriSettlement.shared_paths_bind_all_roles
  , `FormalCash.PCD.FriSettlement.coincident_paths_agree
  , `FormalCash.PCD.FriSettlement.checked_carrier_slot_consumes
  , `FormalCash.PCD.FriPoseidon.checked_poseidon_row_output
  , `FormalCash.PCD.FriPoseidon.sponge_chain_value
  , `FormalCash.PCD.FriPoseidon.sponge_start_value
  , `FormalCash.PCD.FriPoseidon.merkle_chain_value
  , `FormalCash.PCD.FriLookup.exact_bus_recovers_witness
  , `FormalCash.PCD.FriLookup.extension_terminal_coefficients
  , `FormalCash.PCD.FriLookup.fraction_pin_value
  , `FormalCash.PCD.FriRecompose.recompose_rows_recover_witnesses
  , `FormalCash.PCD.FriRecursive.quotient_connection_refines
  , `FormalCash.PCD.FriRecursive.batch_equations_refine
  , `FormalCash.PCD.FriRecursive.checked_child_call
  , `FormalCash.PCD.FriRecursive.recursive_pair_trace
  , `FormalCash.PCD.FriRecursive.recursive_pay_trace
  , `FormalCash.PCD.FriRecursive.recursive_split_trace
  , `FormalCash.PCD.FriRecursive.recursive_merge_trace
  , `FormalCash.PCD.FriRecursive.calls_use_smaller_verifiers
  , `FormalCash.PCD.FriSettlement.same_position_same_leaf
  , `FormalCash.PCD.FriSettlement.bound_openings_agree
  , `FormalCash.PCD.FriLocalStep.amount_rows_conserve
  , `FormalCash.PCD.FriLocalStep.projected_monetary_rows_legal
  , `FormalCash.PCD.FriOpeningLayout.checked_layout
  , `FormalCash.PCD.FriOpeningLayout.checked_request_binding
  , `FormalCash.PCD.FriOpeningLayout.checked_openings_bind_child
  , `FormalCash.PCD.FriPreprocessing.compiled_preprocessing_words
  , `FormalCash.PCD.FriPreprocessing.compiled_preprocessing_extension
  , `FormalCash.PCD.FriPreprocessing.montgomery_cap_word
  , `FormalCash.PCD.FriMmcs.row_index_shift_agrees
  , `FormalCash.PCD.FriMmcs.grouped_rows_unambiguous
  , `FormalCash.PCD.FriMmcs.same_mmcs_cap_binds_query
  , `FormalCash.PCD.FriLookup.bounded_modular_counts_exact
  , `FormalCash.PCD.FriLookup.bounded_bus_recovers_witness
  , `FormalCash.PCD.FriSettlementWitness.canonical_fact_encoding_injective
  , `FormalCash.PCD.FriSettlementWitness.authenticated_fact_matches_index
  , `FormalCash.PCD.FriSettlementWitness.settlement_witness_from_authenticated_fact
  , `FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness
  , `FormalCash.PCD.FriFold.binary_fold_matches_native
  , `FormalCash.PCD.FriFold.arity_four_inserts_current_evaluation
  , `FormalCash.PCD.FriFold.arity_four_fold_matches_native
  , `FormalCash.PCD.FriFold.authenticated_binary_fold
  , `FormalCash.PCD.FriFold.authenticated_arity_four_fold
  , `FormalCash.PCD.FriFold.final_polynomial_evaluation_matches
  , `FormalCash.PCD.FriLookupPolynomial.cleared_identity_binds_multiplicity
  , `FormalCash.PCD.FriLookupPolynomial.cleared_lookup_identity_exact
  , `FormalCash.PCD.FriLookupPolynomial.cleared_witness_checks_recover
  , `FormalCash.PCD.FriSettlementWitness.carrier_slots_consume_inputs
  , `FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness_from_slots
  , `FormalCash.PCD.FriLookupBounds.centered_lookup_count_represents_field_word
  , `FormalCash.PCD.FriLookupBounds.expanded_lookup_length
  , `FormalCash.PCD.FriLookupBounds.trace_lookup_multiplicities_bounded
  , `FormalCash.PCD.FriLookupBounds.trace_lookup_exact_of_cleared_identity
  , `FormalCash.PCD.FriLocalStep.amount_rows_arity
  , `FormalCash.PCD.FriSettlementWitness.carrier_slots_shape
  , `FormalCash.PCD.FriSettlementWitness.ledger_projection_from_checked_rows
  , `FormalCash.PCD.FriSettlementWitness.monetary_settlement_from_checked_rows
  , `FormalCash.PCD.FriQuotient.quotient_chunk_factor
  , `FormalCash.PCD.FriQuotient.quotient_weight_matches_native
  , `FormalCash.PCD.FriQuotient.divisible_coefficients_vanish
  , `FormalCash.PCD.FriQuotient.compiled_trace_rows_from_quotient_identity
  , `FormalCash.PCD.FriAuthorization.asset_leaf_uses_typed_encoding
  , `FormalCash.PCD.FriAuthorization.asset_anchor_uses_typed_encoding
  , `FormalCash.PCD.FriAuthorization.projected_fact_binds_unique_output
  , `FormalCash.PCD.FriAuthorization.indexed_fact_binds_confirmed_opret
  , `FormalCash.PCD.FriAuthorization.checked_asset_map_authorizes
  , `FormalCash.PCD.FriAuthorization.monetary_settlement_from_authorized_map
  , `FormalCash.PCD.FriLogUpRows.checked_fraction_evaluates
  , `FormalCash.PCD.FriLogUpRows.checked_row_evaluates
  , `FormalCash.PCD.FriLogUpRows.checked_table_terminals_give_rational_sum
  , `FormalCash.PCD.FriLogUpRows.clearing_matches_lookup_numerator
  , `FormalCash.PCD.FriLookupBounds.expanded_writers_agree
  , `FormalCash.PCD.FriLookupBounds.exact_trace_bus_recovers_witness
  , `FormalCash.PCD.FriQueryGeometry.checked_rounds_route
  , `FormalCash.PCD.FriQueryGeometry.route_uses_exact_bits
  , `FormalCash.PCD.FriQueryGeometry.query_splits_into_group_and_slot
  , `FormalCash.PCD.FriQueryGeometry.verified_route_bounds_terminal_group
  , `FormalCash.PCD.FriTraceWindow.next_point_is_successor
  , `FormalCash.PCD.FriTraceWindow.domain_points_vanish
  , `FormalCash.PCD.FriTraceWindow.committed_columns_give_row_window
  , `FormalCash.PCD.FriTraceWindow.last_row_selectors
  , `FormalCash.PCD.FriTraceWindow.recovered_columns_satisfy_compiled_air
  , `FormalCash.PCD.FriChildOpeningWitness.exact_bus_recovers_both_child_arguments
  , `FormalCash.PCD.FriChildOpeningWitness.exact_bus_recovers_child_arguments_and_statement
  , `FormalCash.PCD.FriChildOpeningWitness.recovered_argument_authenticates_requests
  , `FormalCash.PCD.FriTraceStatement.projected_expression_evaluates
  , `FormalCash.PCD.FriTraceStatement.projected_trace_satisfies_statement_roots
  , `FormalCash.PCD.FriAdmission.statement_bytes_injective
  , `FormalCash.PCD.FriAdmission.packed_claim_schedule_injective
  , `FormalCash.PCD.FriAdmission.portable_statement_binds_claim
  , `FormalCash.PCD.FriAdmission.admission_checks
  , `FormalCash.PCD.FriAdmission.accepted_portable_words_verify
  , `FormalCash.PCD.FriAdmission.native_child_reencodes_to_accepted_bytes
  , `FormalCash.PCD.FriAdmission.table_identity_satisfies
  , `FormalCash.PCD.FriAdmission.accepted_bytes_satisfy_compiled_trace
  , `FormalCash.PCD.FriAcceptedChildren.satisfying_trace_yields_verified_children
  , `FormalCash.PCD.FriAcceptedChildren.rust_accepted_wrapper_refines
  , `FormalCash.PCD.FriAcceptedSettlement.checked_step_rows_settle_claim
  , `FormalCash.PCD.FriAcceptedSettlement.verified_step_settles_claim
  , `FormalCash.PCD.FriAcceptedSettlement.settled_decomposition_from_verified_wrappers
  , `FormalCash.PCD.FriActionReadout.verified_child_words_refine_actions
  , `FormalCash.PCD.FriActionReadout.decoded_note_trace_is_settled
  , `FormalCash.PCD.FriActionReadout.rust_accepted_action_has_settled_trace
  , `FormalCash.PCD.FriPortableImport.opened_frame_binds_header
  , `FormalCash.PCD.FriPortableImport.statement_words_roundtrip
  , `FormalCash.PCD.FriPortableImport.read_proof_prefix_binds_statement
  , `FormalCash.PCD.FriPortableImport.checked_import_binds_exact_inputs
  , `FormalCash.PCD.FriPortableImport.admitted_proof_contains_expected_statement
  , `FormalCash.PCD.FriPortableImport.portable_import_refines_native_admission
  , `FormalCash.PCD.FriPortableImport.portable_import_recovers_compiled_trace
  , `FormalCash.PCD.FriActionWiring.checked_action_words
  , `FormalCash.PCD.FriActionWiring.pair_wires_refine
  , `FormalCash.PCD.FriActionWiring.pay_wires_refine
  , `FormalCash.PCD.FriActionWiring.split_wires_refine
  , `FormalCash.PCD.FriActionWiring.merge_wires_refine
  , `FormalCash.PCD.FriPayImport.parsed_pay_consumes_body
  , `FormalCash.PCD.FriPayImport.checked_pay_import_binds_decoded_batch
  , `FormalCash.PCD.FriPayTrace.satisfying_pay_leaf_recovers_amounts
  , `FormalCash.PCD.FriPayTrace.statement_reads_from_air
  , `FormalCash.PCD.FriPayTrace.satisfying_pay_trace_projects
  , `FormalCash.PCD.FriPayImport.batch_read_checks_wire_budget
  , `FormalCash.PCD.FriPayImport.decoded_batch_has_wire_budget
  , `FormalCash.PCD.FriLookupBudget.total_le_committed_budget
  , `FormalCash.PCD.FriLookupBudget.committed_budgets_bound_trace
  , `FormalCash.PCD.FriBatchStages.verified_batch_exposes_checks
  , `FormalCash.PCD.FriBatchStages.admitted_pay_exposes_checks
  , `FormalCash.PCD.FriBatchStages.checked_pay_implies_native_acceptance
  , `FormalCash.PCD.FriPrunedPath.projected_path_matches_frontier
  , `FormalCash.PCD.FriPrunedPath.verified_frontier_projects_single_path
  , `FormalCash.PCD.FriAdmission.accepted_bytes_supply_trace_handoff
  , `FormalCash.PCD.FriPayQualification.facts_to_settled_pay
  , `FormalCash.PCD.FriPayQualification.admitted_pay_has_settled_trace
  , `FormalCash.PCD.FriBatchStages.verified_batch_iff_execution
  , `FormalCash.PCD.FriBatchStages.approved_pay_exposes_pinned_execution
  , `FormalCash.PCD.FriBatchStages.valid_execution_binds_pcs
  , `FormalCash.PCD.FriPayImport.batch_read_preserves_suffix
  , `FormalCash.PCD.FriRustBatchReader.position_read_preserves_suffix
  , `FormalCash.PCD.FriRustBatchReader.position_koalabear_read_refines
  , `FormalCash.PCD.FriRustBatchReader.read_batch_proof_refines
  , `FormalCash.PCD.FriRustBatchReader.read_batch_proof_preserves_suffix
  , `FormalCash.PCD.FriPayVerifierBinding.first_pay_verifier_reconstructs
  , `FormalCash.PCD.FriPayVerifierBinding.first_pay_cap_matches_preprocessing_export
  , `FormalCash.PCD.FriPayVerifierBinding.first_pay_verifier_binds_registry
  , `FormalCash.PCD.FriPayVerifierBinding.first_pay_import_exposes_execution
  , `FormalCash.PCD.FriRustPayImport.pay_batch_starts_at_attached_suffix
  , `FormalCash.PCD.FriRustPayImport.decoded_pay_refines_reader
  , `FormalCash.PCD.FriRustPayImport.decoded_pay_supplies_checked_import
  , `FormalCash.PCD.FriPayCompilerLayout.checked_pay_layout_binds_program
  , `FormalCash.PCD.FriPayCompilerLayout.checked_pay_layout_reads_statement
  , `FormalCash.PCD.FriPayChildExecution.checked_pay_child_supplies_settlement
  , `FormalCash.PCD.FriPayChildExecution.admitted_pay_with_child_execution
  ]

/-- All audited `FormalCash` headline theorems exported for `nanoda_lib`. -/
def headlineTargets : List Name :=
  [ `FormalCash.HashCall.encode_injective
  , `FormalCash.HashCall.encode_domain_disjoint
  , `FormalCash.Spec.packKoalaRoot_unpack_roundtrip
  , `FormalCash.Spec.unpackKoalaRoot_pack_roundtrip
  , `FormalCash.Proofs.vesting_locked_before_cliff
  , `FormalCash.Proofs.vesting_no_multi_input_drain
  , `FormalCash.Proofs.htlc_no_refund_before_timeout
  , `FormalCash.Proofs.mint_chain_respects_cap
  , `FormalCash.Proofs.mint_chain_no_fork
  , `FormalCash.Proofs.dag_conservation
  , `FormalCash.Proofs.dag_no_double_spend
  , `FormalCash.Proofs.dag_no_equivocating_transitions
  , `FormalCash.AirBridge.koalabear_dvd_mul
  , `FormalCash.AirBridge.u64AddNoOverflow
  , `FormalCash.AirBridge.u64Conservation
  , `FormalCash.AirBridge.u128MulAdd_eq
  , `FormalCash.AirBridge.transfer_air_refines_conservation
  , `FormalCash.AirBridge.transfer_air_distinct_input_seals
  , `FormalCash.AirBridge.transfer_air_pq_carrier_enforced
  , `FormalCash.AirBridge.mint_air_refines_cap_and_nonce
  , `FormalCash.AirBridge.policy_air_vesting_before_cliff_no_drain
  , `FormalCash.AirBridge.policy_air_vesting_linear_bound
  , `FormalCash.AirBridge.policy_air_vesting_linear_matches_spec
  , `FormalCash.AirBridge.policy_air_htlc_soundness
  , `FormalCash.AirBridge.fold_air_refines_dag_invariants
  , `FormalCash.AirBridge.boundary_valid_carrier_output_equiv
  , `FormalCash.AirBridge.boundary_extract_unique_opret_equiv
  , `FormalCash.AirBridge.boundary_pack_koala_root_equiv
  , `FormalCash.AirBridge.boundary_unpack_koala_root_equiv
  , `FormalCash.AirBridge.boundary_bytes_lt_equiv
  , `FormalCash.AirBridge.boundary_is_sorted_unique_equiv
  , `FormalCash.AirBridge.boundary_verify_merkle_proof_equiv
  , `FormalCash.AirBridge.translate_sound
  ] ++ pcdSharedTargets ++ pcdFriTargets

def exportCert (outPath : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `FormalCash }] {}
  let metaLine :=
    s!"\{\"meta\":\{\"exporter\":\{\"name\":\"formal_cash_cert_export\",\"version\":\"3.1.0\"},\"format\":\{\"version\":\"3.1.0\"},\"lean\":\{\"githash\":{jsonEscape Lean.githash},\"version\":{jsonEscape Lean.versionString}}}}"
  let initState : ExportState :=
    { env := env, recMap := buildRecMap env, lines := #[metaLine] }
  let (_, finalState) ← (do
    for t in headlineTargets do
      visitConst t).run initState
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath (String.intercalate "\n" finalState.lines.toList ++ "\n")
  IO.println s!"Exported {headlineTargets.length} headline theorems ({finalState.visited.size} declarations, {finalState.lines.size} NDJSON lines) to {outPath}"

end FormalCash.CertExport

def main (args : List String) : IO Unit := do
  let outPath : System.FilePath := match args with
    | p :: _ => ⟨p⟩
    | [] => ⟨"../target/formal_cash_cert.export"⟩
  FormalCash.CertExport.exportCert outPath
