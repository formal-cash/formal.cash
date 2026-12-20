/-
  FormalCash/AirBridge/PrimeTranslation.lean

  `PrimeIR` AST lifting and soundness proof adapted from
  `zhabu-hydrogen/formal/FormalVM/PrimeTranslation.lean` to match
  `FormalCash.AirBridge.IrOp` and `evalIrProgram` (zero Mathlib, zero `sorry`).
-/

import FormalCash.AirBridge.ExportedSpecs

namespace FormalCash.AirBridge

/-- Lifted polynomial AST node corresponding to `IrOp` DAG nodes. -/
inductive PrimeExpr where
  | lit (v : Nat)
  | mainLocal (col : Nat)
  | mainNext (col : Nat)
  | prepLocal (col : Nat)
  | prepNext (col : Nat)
  | pubVal (idx : Nat)
  | isFirst
  | isLast
  | isTrans
  | add (a b : PrimeExpr)
  | sub (a b : PrimeExpr)
  | mul (a b : PrimeExpr)
  | neg (a : PrimeExpr)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Evaluate a lifted `PrimeExpr` in `IrRowEnv` modulo `KOALABEAR_P`. -/
def evalPrimeExpr (env : IrRowEnv) : PrimeExpr → Nat
  | .lit v => v % KOALABEAR_P
  | .mainLocal c => env.mainLocal c % KOALABEAR_P
  | .mainNext c => env.mainNext c % KOALABEAR_P
  | .prepLocal c => env.prepLocal c % KOALABEAR_P
  | .prepNext c => env.prepNext c % KOALABEAR_P
  | .pubVal i => env.publicVal i % KOALABEAR_P
  | .isFirst => if env.isFirst then 1 else 0
  | .isLast => if env.isLast then 1 else 0
  | .isTrans => if env.isTransition then 1 else 0
  | .add a b => (evalPrimeExpr env a + evalPrimeExpr env b) % KOALABEAR_P
  | .sub a b => (evalPrimeExpr env a + KOALABEAR_P - evalPrimeExpr env b % KOALABEAR_P) % KOALABEAR_P
  | .mul a b => (evalPrimeExpr env a * evalPrimeExpr env b) % KOALABEAR_P
  | .neg a => (KOALABEAR_P - evalPrimeExpr env a % KOALABEAR_P) % KOALABEAR_P

/-- Decode one `IrOp` into a `PrimeExpr`, checking backward DAG references into `prev`. -/
def decodeOp (prev : Array PrimeExpr) : IrOp → Option PrimeExpr
  | .const v => some (.lit v)
  | .mainLocal c => some (.mainLocal c)
  | .mainNext c => some (.mainNext c)
  | .prepLocal c => some (.prepLocal c)
  | .prepNext c => some (.prepNext c)
  | .publicVal i => some (.pubVal i)
  | .flag .firstRow => some .isFirst
  | .flag .lastRow => some .isLast
  | .flag .transition => some .isTrans
  | .add a b =>
    (prev[a]?).bind fun ea =>
      (prev[b]?).map fun eb => .add ea eb
  | .sub a b =>
    (prev[a]?).bind fun ea =>
      (prev[b]?).map fun eb => .sub ea eb
  | .mul a b =>
    (prev[a]?).bind fun ea =>
      (prev[b]?).map fun eb => .mul ea eb
  | .neg a =>
    (prev[a]?).map fun ea => .neg ea

/-- Translate a `List IrOp` DAG and `roots` into lifted `PrimeExpr`s. -/
def translateOps (ops : List IrOp) (roots : List Nat) : Option (List PrimeExpr) :=
  (ops.foldlM (fun acc op => (decodeOp acc op).map acc.push) #[]).bind fun exprs =>
    roots.mapM (fun r => exprs[r]?)

private def evalIrStep (env : IrRowEnv) (acc : List Nat) (op : IrOp) : List Nat :=
  let get (idx : Nat) : Nat := acc[idx]?.getD 0
  let v := match op with
    | .const c => c % KOALABEAR_P
    | .mainLocal c => env.mainLocal c % KOALABEAR_P
    | .mainNext c => env.mainNext c % KOALABEAR_P
    | .prepLocal c => env.prepLocal c % KOALABEAR_P
    | .prepNext c => env.prepNext c % KOALABEAR_P
    | .publicVal i => env.publicVal i % KOALABEAR_P
    | .flag .firstRow => if env.isFirst then 1 else 0
    | .flag .lastRow => if env.isLast then 1 else 0
    | .flag .transition => if env.isTransition then 1 else 0
    | .add a b => (get a + get b) % KOALABEAR_P
    | .sub a b => (get a + KOALABEAR_P - get b % KOALABEAR_P) % KOALABEAR_P
    | .mul a b => (get a * get b) % KOALABEAR_P
    | .neg a => (KOALABEAR_P - get a % KOALABEAR_P) % KOALABEAR_P
  acc ++ [v]

private theorem get_list_map (f : PrimeExpr → Nat) (xs : Array PrimeExpr) (i : Nat) (e : PrimeExpr)
    (h : xs[i]? = some e) :
    ((xs.toList.map f)[i]?).getD 0 = f e := by
  have hlist : xs.toList[i]? = some e := by simpa [Array.getElem?_toList] using h
  simp [List.getElem?_map, hlist]

private theorem decodeOp_eval (prev : Array PrimeExpr) (op : IrOp) (e : PrimeExpr)
    (h : decodeOp prev op = some e) (env : IrRowEnv) :
    evalIrStep env (prev.toList.map (evalPrimeExpr env)) op =
      (prev.push e).toList.map (evalPrimeExpr env) := by
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  cases op with
  | const v =>
    simp [decodeOp] at h; subst h; rfl
  | mainLocal c =>
    simp [decodeOp] at h; subst h; rfl
  | mainNext c =>
    simp [decodeOp] at h; subst h; rfl
  | prepLocal c =>
    simp [decodeOp] at h; subst h; rfl
  | prepNext c =>
    simp [decodeOp] at h; subst h; rfl
  | publicVal i =>
    simp [decodeOp] at h; subst h; rfl
  | flag f =>
    cases f <;> (simp [decodeOp] at h; subst h; rfl)
  | add a b =>
    simp only [decodeOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨ea, ha, eb, hb, rfl⟩
    simp only [evalIrStep, get_list_map (evalPrimeExpr env) prev a ea ha,
      get_list_map (evalPrimeExpr env) prev b eb hb]
    rfl
  | sub a b =>
    simp only [decodeOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨ea, ha, eb, hb, rfl⟩
    simp only [evalIrStep, get_list_map (evalPrimeExpr env) prev a ea ha,
      get_list_map (evalPrimeExpr env) prev b eb hb]
    rfl
  | mul a b =>
    simp only [decodeOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨ea, ha, eb, hb, rfl⟩
    simp only [evalIrStep, get_list_map (evalPrimeExpr env) prev a ea ha,
      get_list_map (evalPrimeExpr env) prev b eb hb]
    rfl
  | neg a =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    rcases h with ⟨ea, ha, rfl⟩
    simp only [evalIrStep, get_list_map (evalPrimeExpr env) prev a ea ha]
    rfl

private theorem foldl_eval (ops : List IrOp) (env : IrRowEnv) (xs ys : Array PrimeExpr)
    (h : ops.foldlM (fun acc op => (decodeOp acc op).map acc.push) xs = some ys) :
    ops.foldl (evalIrStep env) (xs.toList.map (evalPrimeExpr env)) =
      ys.toList.map (evalPrimeExpr env) := by
  induction ops generalizing xs with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | cons op rest ih =>
    simp only [List.foldlM_cons] at h
    cases hd : decodeOp xs op with
    | none => simp [hd] at h
    | some e =>
      simp only [hd, Option.map_some] at h
      rw [List.foldl_cons, decodeOp_eval xs op e hd env]
      exact ih (xs.push e) h

private theorem roots_eval (env : IrRowEnv) (xs : Array PrimeExpr) (roots : List Nat)
    (exprs : List PrimeExpr) (h : roots.mapM (fun r => xs[r]?) = some exprs) :
    roots.map (fun r => ((xs.toList.map (evalPrimeExpr env))[r]?).getD 0) =
      exprs.map (evalPrimeExpr env) := by
  induction roots generalizing exprs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | cons r rest ih =>
    cases hr : xs[r]? with
    | none => simp [hr] at h
    | some e =>
      cases hrest : List.mapM (fun r => xs[r]?) rest with
      | none => simp [hr, hrest] at h
      | some tail =>
        have h' : some (e :: tail) = some exprs := by
          simpa [hr, hrest] using h
        cases h'
        simp only [List.map_cons, get_list_map (evalPrimeExpr env) xs r e hr, ih tail hrest]

/-- Soundness of `translateOps`: whenever `translateOps ops roots = some exprs`,
    evaluating `exprs` via `evalPrimeExpr` matches `evalIrProgram` bit-for-bit on every row. -/
theorem translate_sound (ops : List IrOp) (roots : List Nat) (exprs : List PrimeExpr)
    (h : translateOps ops roots = some exprs) (env : IrRowEnv) :
    roots.map (fun r => (evalIrProgram env ops)[r]?.getD 0) = exprs.map (evalPrimeExpr env) := by
  unfold translateOps at h
  obtain ⟨xs, hfold, hroots⟩ := Option.bind_eq_some_iff.mp h
  have heval : evalIrProgram env ops = xs.toList.map (evalPrimeExpr env) := by
    change List.foldl (evalIrStep env) [] ops = xs.toList.map (evalPrimeExpr env)
    exact foldl_eval ops env #[] xs hfold
  rw [heval]
  exact roots_eval env xs roots exprs hroots

end FormalCash.AirBridge
