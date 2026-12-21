import FormalCash.PCD.Backend.FriActionReadout

namespace FormalCash.PCD.FriActionWiring

open Fri (ArtifactPin)
open FriLinks FriWrappers FriActionReadout

/-- Wire order at the two verifier calls and at the public Statement sink.
    The checked ALU links and all three statements use one scalar assignment. -/
structure Wires where
  left : List Nat
  right : List Nat
  statement : List Nat
  links : List Link

def Wires.check (wires : Wires) (rows : List AddRow) (zeroes : List Nat)
    (parents outputs slot : Nat) : Bool :=
  decide (slot < outputs ∧ wires.left.length = 89 * parents ∧
    wires.right.length = 89 * (parents + outputs) ∧
    wires.links.map Link.left = wires.left ∧
    wires.links.map Link.right = wires.right.take wires.left.length ∧
    wires.statement = (wires.right.drop (wires.left.length + 89 * slot)).take 89) &&
    wires.links.all (checkLink rows zeroes)

theorem checked_action_words {wires : Wires} {rows : List AddRow} {zeroes : List Nat}
    {parents outputs slot : Nat} {value : Nat → Nat}
    (checked : wires.check rows zeroes parents outputs slot = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (constHolds : ∀ wire ∈ zeroes, value wire = 0)
    (canonical : ∀ wire, value wire < AirBridge.KOALABEAR_P) :
    wires.left.map value = (wires.right.map value).take (89 * parents) ∧
    wires.statement.map value =
      ((wires.right.map value).drop (89 * parents + 89 * slot)).take 89 := by
  simp only [Wires.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨_, leftSize, _, leftOrder, rightOrder, statementOrder⟩, linksChecked⟩ := checked
  have linked := compiled_link_statement linksChecked addHolds constHolds canonical
  change wires.links.map (value ∘ Link.left) = wires.links.map (value ∘ Link.right) at linked
  rw [← List.map_map, ← List.map_map, leftOrder, rightOrder, List.map_take, leftSize] at linked
  exact ⟨linked, by rw [statementOrder, List.map_take, List.map_drop, leftSize]⟩

theorem pair_wires_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {pin leftPin rightPin : ArtifactPin} {left right first second : ClaimWords}
    {pair : PairClaim} {wires : Wires} {value : Nat → Nat}
    (checked : pin.check registry pin = true)
    (leftEdge : FriDecomposition.Child registry pin leftPin)
    (rightEdge : FriDecomposition.Child registry pin rightPin)
    (leftOK : verify leftPin left.words) (rightOK : verify rightPin right.words)
    (leftValues : wires.left.map value = left.words) (rightValues : wires.right.map value = right.words)
    (statementOrder : wires.statement = wires.left ++ wires.right)
    (statementValues : wires.statement.map value = first.words ++ second.words)
    (ordered : PairClaim.mkOrdered left.claim right.claim = some pair) :
    FriDecomposition.PairTrace registry (note verify) pin first.claim second.claim := by
  rw [statementOrder, List.map_append, leftValues, rightValues] at statementValues
  exact pair_words_refine checked leftEdge rightEdge leftOK rightOK statementValues ordered

variable {Proof F : Type} {registry : List ArtifactPin} {verify : WordVerifier}
  {role : ArtifactPin → Qualification.Action → Prop} {left right : FriRecursive.ChildCall F Proof}
  {wires : Wires} {value : Nat → Nat} {exported : ClaimWords}

theorem pay_wires_equal {prior input output : ClaimWords}
    (parentWords : left.words = prior.words) (stepWords : right.words = input.words ++ output.words)
    (leftValues : wires.left.map value = left.words) (rightValues : wires.right.map value = right.words)
    (statementValues : wires.statement.map value = exported.words)
    (links : wires.left.map value = (wires.right.map value).take 89)
    (slot : wires.statement.map value = ((wires.right.map value).drop 89).take 89) :
    prior.words = input.words ∧ output.words = exported.words := by
  rw [leftValues, rightValues, parentWords, stepWords, ← input.width,
    List.take_left] at links
  rw [statementValues, rightValues, stepWords, ← input.width, List.drop_left, input.width] at slot
  rw [← output.width, List.take_length] at slot
  exact ⟨links, slot.symm⟩

theorem pay_wires_refine {prior input output : ClaimWords}
    (parentWords : left.words = prior.words) (stepWords : right.words = input.words ++ output.words)
    (purpose : role right.pin .pay)
    (leftValues : wires.left.map value = left.words) (rightValues : wires.right.map value = right.words)
    (statementValues : wires.statement.map value = exported.words)
    (links : wires.left.map value = (wires.right.map value).take 89)
    (slot : wires.statement.map value = ((wires.right.map value).drop 89).take 89) :
    Projection registry verify role left right exported := by
  obtain ⟨inputLink, outputLink⟩ := pay_wires_equal parentWords stepWords
    leftValues rightValues statementValues links slot
  exact .pay parentWords stepWords purpose inputLink outputLink

theorem split_wires_refine {prior input first second projected : ClaimWords} {slot : Nat}
    (parentWords : left.words = prior.words)
    (stepWords : right.words = input.words ++ (first.words ++ second.words))
    (purpose : role right.pin .split)
    (leftValues : wires.left.map value = left.words) (rightValues : wires.right.map value = right.words)
    (statementValues : wires.statement.map value = exported.words)
    (links : wires.left.map value = (wires.right.map value).take 89)
    (selectedWords : wires.statement.map value = ((wires.right.map value).drop (89 + 89 * slot)).take 89)
    (selects : ([first, second] : List ClaimWords)[slot]? = some projected) :
    Projection registry verify role left right exported := by
  rw [leftValues, rightValues, parentWords, stepWords, ← input.width, List.take_left] at links
  rw [statementValues, rightValues, stepWords, ← List.drop_drop, ← input.width, List.drop_left, input.width]
    at selectedWords
  cases slot with
  | zero =>
    have eq : first = projected := by simpa using selects
    subst projected
    simp only [Nat.mul_zero, List.drop_zero] at selectedWords
    rw [← first.width, List.take_left] at selectedWords
    exact .split parentWords stepWords purpose links selects selectedWords.symm
  | succ slot =>
    cases slot with
    | zero =>
      have eq : second = projected := by simpa using selects
      subst projected
      change exported.words = ((first.words ++ second.words).drop 89).take 89 at selectedWords
      rw [← first.width, List.drop_left, first.width, ← second.width, List.take_length] at selectedWords
      exact .split parentWords stepWords purpose links selects selectedWords.symm
    | succ slot =>
      change none = some projected at selects
      contradiction

theorem merge_wires_refine {first second inputFirst inputSecond output : ClaimWords}
    (pairWords : left.words = first.words ++ second.words)
    (decodedPair : verify left.pin (first.words ++ second.words) →
      FriDecomposition.PairTrace registry (note verify) left.pin first.claim second.claim)
    (stepWords : right.words = (inputFirst.words ++ inputSecond.words) ++ output.words)
    (purpose : role right.pin .merge)
    (leftValues : wires.left.map value = left.words) (rightValues : wires.right.map value = right.words)
    (statementValues : wires.statement.map value = exported.words)
    (links : wires.left.map value = (wires.right.map value).take 178)
    (slot : wires.statement.map value = ((wires.right.map value).drop 178).take 89) :
    Projection registry verify role left right exported := by
  have width : (inputFirst.words ++ inputSecond.words).length = 178 := by
    simp [inputFirst.width, inputSecond.width]
  rw [leftValues, rightValues, pairWords, stepWords, ← width, List.take_left] at links
  rw [statementValues, rightValues, stepWords, ← width, List.drop_left,
    ← output.width, List.take_length] at slot
  exact .merge pairWords decodedPair stepWords purpose links slot.symm

end FormalCash.PCD.FriActionWiring
