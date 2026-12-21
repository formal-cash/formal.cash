import FormalCash.PCD.Backend.FriActionWiring

namespace FormalCash.PCD.FriPayCompilerLayout

open FriActionWiring FriLinks

/-- The public targets, Statement sink, and ordinary ALU rows read from
    the approved compiler program. The artifact audit binds this program
    to its verifier pin before the layout is used. -/
structure ProgramWiring where
  publicTargets : List Nat
  statementSink : List Nat
  adds : List AddRow
  zeroes : List Nat

def checkPayLayout (program : ProgramWiring) (wires : Wires) : Bool :=
  (wires.left ++ wires.right).all program.publicTargets.contains &&
    (wires.statement == program.statementSink) &&
    wires.check program.adds program.zeroes 1 1 0

theorem checked_pay_layout_binds_program {program : ProgramWiring} {wires : Wires}
    (checked : checkPayLayout program wires = true) :
    (∀ wire ∈ wires.left ++ wires.right, wire ∈ program.publicTargets) ∧
    wires.statement = program.statementSink ∧
    wires.check program.adds program.zeroes 1 1 0 = true := by
  simp only [checkPayLayout, Bool.and_eq_true, beq_iff_eq] at checked
  exact ⟨fun wire present => List.contains_iff_mem.mp (List.all_eq_true.mp checked.1.1 wire present),
    checked.1.2, checked.2⟩

/-- The checked compiler metadata supplies the ordered Pay equations at
    the actual Statement sink for any satisfying scalar assignment. -/
theorem checked_pay_layout_reads_statement {program : ProgramWiring} {wires : Wires}
    {value : Nat → Nat} (checked : checkPayLayout program wires = true)
    (adds : ∀ row ∈ program.adds, AddRow.Holds value row)
    (zeroes : ∀ wire ∈ program.zeroes, value wire = 0)
    (canonical : ∀ wire, value wire < AirBridge.KOALABEAR_P) :
    wires.left.map value = (wires.right.map value).take 89 ∧
    program.statementSink.map value = ((wires.right.map value).drop 89).take 89 := by
  obtain ⟨_, sink, valid⟩ := checked_pay_layout_binds_program checked
  simpa only [sink, Nat.mul_one, Nat.mul_zero, Nat.add_zero] using
    checked_action_words valid adds zeroes canonical

end FormalCash.PCD.FriPayCompilerLayout
