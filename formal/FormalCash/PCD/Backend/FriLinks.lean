import FormalCash.PCD.Backend.Fri
import FormalCash.AirBridge.KoalaField

namespace FormalCash.PCD.FriLinks

open FormalCash.AirBridge (KOALABEAR_P)

/-- An Add row of the baseline ALU. In the extension field this equation
    holds independently for each basis coefficient. -/
structure AddRow where
  left : Nat
  right : Nat
  out : Nat
  deriving DecidableEq

def AddRow.Holds (value : Nat → Nat) (row : AddRow) : Prop :=
  (value row.left + value row.right) % KOALABEAR_P = value row.out

structure Link where
  left : Nat
  right : Nat
  difference : Nat
  negative : Nat
  sum : Nat
  zero : Nat

/-- The subtraction rows are represented as backward adds by Plonky3.
    The equality connection uses one witness for both computed outputs. -/
def Link.rows (link : Link) : List AddRow :=
  [⟨link.right, link.difference, link.left⟩,
   ⟨link.left, link.negative, link.zero⟩,
   ⟨link.left, link.negative, link.sum⟩]

def checkLink (rows : List AddRow) (zeroes : List Nat) (link : Link) : Bool :=
  decide (link.difference = link.sum ∧ link.zero ∈ zeroes) &&
    link.rows.all fun row => decide (row ∈ rows)

theorem compiled_link_equal {rows : List AddRow} {zeroes : List Nat}
    {link : Link} {value : Nat → Nat}
    (checked : checkLink rows zeroes link = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (constHolds : ∀ wire ∈ zeroes, value wire = 0)
    (canonical : ∀ wire, value wire < KOALABEAR_P) : value link.left = value link.right := by
  simp only [checkLink, Bool.and_eq_true, decide_eq_true_eq] at checked
  have satisfies row (member : row ∈ link.rows) : AddRow.Holds value row :=
    addHolds row (of_decide_eq_true (List.all_eq_true.mp checked.2 row member))
  have subtract := satisfies ⟨link.right, link.difference, link.left⟩ (by simp [Link.rows])
  have negate := satisfies ⟨link.left, link.negative, link.zero⟩ (by simp [Link.rows])
  have addBack := satisfies ⟨link.left, link.negative, link.sum⟩ (by simp [Link.rows])
  simp only [AddRow.Holds] at subtract negate addBack
  have zero := constHolds _ checked.1.2
  rw [checked.1.1, ← addBack, negate, zero, Nat.add_zero,
    Nat.mod_eq_of_lt (canonical _)] at subtract
  exact subtract.symm

theorem compiled_link_statement {rows : List AddRow} {zeroes : List Nat}
    {links : List Link} {value : Nat → Nat}
    (checked : links.all (checkLink rows zeroes) = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (constHolds : ∀ wire ∈ zeroes, value wire = 0)
    (canonical : ∀ wire, value wire < KOALABEAR_P) :
    links.map (fun link => value link.left) = links.map (fun link => value link.right) := by
  exact List.map_congr_left fun link member =>
    compiled_link_equal (List.all_eq_true.mp checked link member) addHolds constHolds canonical

abbrev WitnessTuple := Nat × List Nat

/-- Under the lookup multiset contract, an active receiving tuple agrees
    with the canonical witness at its wire ID. Multiplicity is represented by
    repeating a wire in the witness-table sends. -/
theorem witness_bus_value {sendIds : List Nat} {receives : List WitnessTuple}
    {value : Nat → List Nat}
    (balance : (sendIds.map fun wire => (wire, value wire)).Perm receives)
    {wire : Nat} {coefficients : List Nat} (received : (wire, coefficients) ∈ receives) :
    value wire = coefficients := by
  obtain ⟨sent, _, tuple⟩ := List.mem_map.mp (balance.mem_iff.mpr received)
  cases tuple
  rfl

/-- The active Statement row constrains coefficient zero against the public
    value, and consumes the full base-field tuple through WitnessChecks. -/
theorem statement_active_binds_witness
    {sendIds : List Nat} {receives : List WitnessTuple} {value : Nat → List Nat}
    (balance : (sendIds.map fun wire => (wire, value wire)).Perm receives)
    {wire main expected : Nat}
    (mainCanonical : main < KOALABEAR_P) (expectedCanonical : expected < KOALABEAR_P)
    (activeConstraint : (1 * ((main + KOALABEAR_P - expected) % KOALABEAR_P)) % KOALABEAR_P = 0)
    (received : (wire, [main, 0, 0, 0]) ∈ receives) :
    value wire = [expected, 0, 0, 0] := by
  simp only [Nat.one_mul, Nat.mod_mod] at activeConstraint
  have equal : main = expected := by
    simp only [KOALABEAR_P] at *
    omega
  rw [← equal]
  exact witness_bus_value balance received

end FormalCash.PCD.FriLinks
