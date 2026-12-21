import FormalCash.PCD.SettlementHash

namespace FormalCash.PCD.FriPoseidonRounds

/-- Symbolic operations used by the deployed width-16 Poseidon2 round
    constraints. The checker supplies canonical indices in the exported DAG. -/
structure Ops (α : Type) where
  main : Nat → α
  const : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

private def sum {α : Type} (op : Ops α) (terms : List α) : α :=
  match terms with
  | [] => op.const 0
  | x :: xs => xs.foldl op.add x

private def external {α : Type} [Inhabited α] (op : Ops α) (state : Array α) : Array α := Id.run do
  let mut layer := state
  for block in [:4] do
    let i := 4 * block
    let a := state[i]!
    let b := state[i+1]!
    let c := state[i+2]!
    let d := state[i+3]!
    let ab := op.add a b
    let cd := op.add c d
    let total := op.add ab cd
    let withB := op.add total b
    let withD := op.add total d
    layer := layer.set! i (op.add withB ab)
    layer := layer.set! (i+1) (op.add withB (op.add c c))
    layer := layer.set! (i+2) (op.add withD cd)
    layer := layer.set! (i+3) (op.add withD (op.add a a))
  let sums := (List.range 4).toArray.map fun i =>
    sum op [layer[i]!, layer[i+4]!, layer[i+8]!, layer[i+12]!]
  return (List.range 16).toArray.map fun i => op.add layer[i]! sums[i%4]!

private def internal {α : Type} [Inhabited α] (op : Ops α) (state : Array α) : Array α := Id.run do
  let partialSum := sum op ((state.extract 1 16).toList)
  let total := op.add partialSum state[0]!
  let double := fun x => op.add x x
  let times3 := fun x => op.add (double x) x
  let times4 := fun x => double (double x)
  let halve := fun x => op.mul x (op.const 1065353217)
  let over256 := fun x => op.mul x (op.const 2122383361)
  let over8 := fun x => op.mul x (op.const 1864368129)
  let over16 := fun x => op.mul x (op.const 1997537281)
  let over16M := fun x => op.mul x (op.const 2130706306)
  return #[
    op.sub partialSum state[0]!,
    op.add state[1]! total,
    op.add (double state[2]!) total,
    op.add (halve state[3]!) total,
    op.add (op.add total (double state[4]!)) state[4]!,
    op.add total (times4 state[5]!),
    op.sub total (halve state[6]!),
    op.sub total (times3 state[7]!),
    op.sub total (times4 state[8]!),
    op.add (over256 state[9]!) total,
    op.add (over8 state[10]!) total,
    op.add (over16M state[11]!) total,
    op.sub total (over256 state[12]!),
    op.sub total (over8 state[13]!),
    op.sub total (over16 state[14]!),
    op.sub total (over16M state[15]!)]

private def cube {α : Type} (op : Ops α) (x : α) : α := op.mul (op.mul x x) x

private def columns {α : Type} (op : Ops α) (start width : Nat) : Array α :=
  (List.range' start width).toArray.map op.main

private def full {α : Type} [Inhabited α] (op : Ops α) (state : Array α)
    (constants : Array UInt64) : Array α :=
  external op ((List.range 16).toArray.map fun i =>
    cube op (op.add state[i]! (op.const constants[i]!.toNat)))

/-- The 148 unconditional round equations, in the order emitted by the
    deployed AIR. Each equation constrains one post-round trace column. -/
def expected {α : Type} [Inhabited α] (op : Ops α) : Array α := Id.run do
  let mut state := external op (columns op 0 16)
  let mut constraints := #[]
  let mut next := 16
  for constants in poseidon2InitialRounds do
    let post := full op state constants
    for i in [:16] do
      constraints := constraints.push (op.sub post[i]! (op.main (next + i)))
    state := columns op next 16
    next := next + 16
  for constant in poseidon2InternalRounds do
    let post := cube op (op.add state[0]! (op.const constant.toNat))
    constraints := constraints.push (op.sub post (op.main next))
    state := internal op (state.set! 0 (op.main next))
    next := next + 1
  for constants in poseidon2FinalRounds do
    let post := full op state constants
    for i in [:16] do
      constraints := constraints.push (op.sub post[i]! (op.main (next + i)))
    state := columns op next 16
    next := next + 16
  return constraints

structure ChainingOps (α : Type) extends Ops α where
  next : Nat → α
  nextPrep : Nat → α
  transition : α

/-- The 42 wrapper equations before the permutation schedule in the
    qualification AIR. This suffix's role selectors come from preprocessing. -/
def expectedChaining {α : Type} (op : ChainingOps α) : List α :=
  let bit := op.main 164
  let nextBit := op.next 164
  let one := op.const 1
  let tag := op.nextPrep 11
  let bool := op.mul bit (op.sub bit one)
  let continuation := (List.range 16).map fun i =>
    let diff := op.sub (op.next i) (op.main (148 + i))
    let tagged := if i = 8 then op.sub diff tag else diff
    op.mul op.transition (op.mul (op.nextPrep (4 * (i / 4) + 2)) tagged)
  let starts := (List.range' 8 8).map fun i =>
    let value := if i = 8 then op.sub (op.next i) tag else op.next i
    op.mul (op.nextPrep 15) value
  let merkle := fun (right : Bool) => (List.range 8).map fun i =>
    let index := if right then 8 + i else i
    let direction := if right then nextBit else op.sub one nextBit
    let gate := op.mul (op.nextPrep (4 * (i / 4) + 3)) direction
    op.mul op.transition (op.mul gate (op.sub (op.next index) (op.main (148 + i))))
  [bool] ++ continuation ++ starts ++ merkle false ++ merkle true ++
    [op.mul (op.sub one (op.nextPrep 23)) nextBit]

end FormalCash.PCD.FriPoseidonRounds
