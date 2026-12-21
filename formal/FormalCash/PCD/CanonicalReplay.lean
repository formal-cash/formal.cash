import FormalCash.PCD.Qualification

namespace FormalCash.PCD.CanonicalReplay

open Qualification

private def unique : List Event → List Event
  | [] => []
  | e :: rest => e :: (unique rest).filter (· != e)

private theorem mem_unique {event : Event} {events : List Event} :
    event ∈ unique events ↔ event ∈ events := by
  induction events with
  | nil => simp [unique]
  | cons head rest ih =>
    simp [unique, List.mem_filter, ih]
    by_cases h : event = head <;> simp [h]

private theorem unique_nodup (events : List Event) : (unique events).Nodup := by
  induction events with
  | nil => exact List.nodup_nil
  | cons head rest ih =>
    rw [unique, List.nodup_cons]
    exact ⟨by simp, (List.filter_sublist).nodup ih⟩

/-- Take each record once and order by canonical event position. Agreement
    forbids choosing between two different records at the same position. -/
def union (left right : List Event) : List Event :=
  (unique (left ++ right)).mergeSort (fun a b => a.ordinal ≤ b.ordinal)

theorem mem_union {left right : List Event} {event : Event} :
    event ∈ union left right ↔ event ∈ left ∨ event ∈ right := by
  simp [union, mem_unique]

def allOutputs (events : List Event) : List Entry := events.flatMap Event.outputs

def allInputs (events : List Event) : List OutputRef := events.flatMap Event.inputs

def live (events : List Event) : List Entry :=
  (allOutputs events).filter fun output => !(allInputs events).contains output.1

def state (events : List Event) : Ledger :=
  ⟨events.length, if events = [] then 0 else 100, live events⟩

/-- Local checks on a record and its producer slots. The amount equation uses
    the producer outputs, before determining whether they are still live. -/
structure Local (events : List Event) (event : Event) : Prop where
  arity : event.action.arity = (event.inputs.length, event.amounts.length)
  distinctInputs : event.inputs.Nodup
  positive : (event.amounts.all fun amount => 0 < amount) = true
  mintPosition : event.action = .mint ↔ event.ordinal = 0
  producers : ∀ ref ∈ event.inputs, ∃ entry ∈ allOutputs events, entry.1 = ref
  earlier : ∀ ref ∈ event.inputs, ref.1 < event.ordinal
  inputCount : ((allOutputs events).filter event.spends).length = event.inputs.length
  conserves : total event.outputs = total ((allOutputs events).filter event.spends) + event.issuance

/-- Compatibility is expressed on records and edges, independently of replay.
    No two distinct canonical events consume the same slot. -/
structure Compatible (left right : List Event) : Prop where
  agreement : ∀ a ∈ left ++ right, ∀ b ∈ left ++ right, a.ordinal = b.ordinal → a = b
  dense : ∀ before event after, union left right = before ++ event :: after →
    event.ordinal = before.length
  localChecks : ∀ event ∈ union left right, Local (union left right) event
  oneConsumer : ∀ a ∈ union left right, ∀ b ∈ union left right, a ≠ b →
    ∀ ref ∈ a.inputs, ref ∉ b.inputs

private theorem ordinal_of_output {event : Event} {output : Entry} (h : output ∈ event.outputs) :
    output.1.1 = event.ordinal := by
  obtain ⟨⟨value, slot⟩, _, rfl⟩ := List.mem_map.mp h
  rfl

private theorem mem_inputs {events : List Event} {ref : OutputRef} :
    ref ∈ allInputs events ↔ ∃ event ∈ events, ref ∈ event.inputs :=
  List.mem_flatMap

private theorem append_outputs (before after : List Event) :
    allOutputs (before ++ after) = allOutputs before ++ allOutputs after :=
  List.flatMap_append

private theorem append_inputs (before after : List Event) :
    allInputs (before ++ after) = allInputs before ++ allInputs after :=
  List.flatMap_append

private theorem ordered_union {left right : List Event} :
    (union left right).Pairwise (fun a b => a.ordinal ≤ b.ordinal) := by
  unfold union
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : Event) => decide (a.ordinal ≤ b.ordinal))
    (by intro a b c ab bc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (unique (left ++ right))

private theorem union_nodup (left right : List Event) : (union left right).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (unique_nodup _)

theorem compatible_union_comm {left right : List Event} (compat : Compatible left right) :
    union left right = union right left := by
  apply List.Perm.eq_of_pairwise (le := fun a b => a.ordinal ≤ b.ordinal) ?_
    ordered_union ordered_union
  · apply List.perm_iff_count.mpr
    intro event
    rw [(union_nodup left right).count, (union_nodup right left).count]
    simp [mem_union, or_comm]
  · intro a b ha hb ab ba
    exact compat.agreement a (List.mem_append.mpr (mem_union.mp ha))
      b (List.mem_append.mpr ((mem_union.mp hb).symm)) (Nat.le_antisymm ab ba)

private theorem strictly_ordered {left right : List Event}
    (agreement : ∀ a ∈ left ++ right, ∀ b ∈ left ++ right, a.ordinal = b.ordinal → a = b) :
    (union left right).Pairwise (fun a b => a.ordinal < b.ordinal) := by
  refine ((ordered_union (left := left) (right := right)).and (union_nodup left right)).imp_of_mem ?_
  intro a b ha hb h
  have ha' : a ∈ left ++ right := List.mem_append.mpr (mem_union.mp ha)
  have hb' : b ∈ left ++ right := List.mem_append.mpr (mem_union.mp hb)
  have ne : a.ordinal ≠ b.ordinal := fun he => h.2 (agreement a ha' b hb' he)
  omega

/-- Coverage of the no-gap canonical interval establishes exact replay positions. -/
theorem union_dense_of_coverage {left right : List Event} {endOrdinal : Nat}
    (agreement : ∀ a ∈ left ++ right, ∀ b ∈ left ++ right, a.ordinal = b.ordinal → a = b)
    (coverage : ∀ ordinal, ordinal < endOrdinal ↔
      ∃ e ∈ left ++ right, e.ordinal = ordinal) :
    ∀ before event after, union left right = before ++ event :: after →
      event.ordinal = before.length := by
  have sorted : ((union left right).map Event.ordinal).Pairwise (· < ·) :=
    List.pairwise_map.mpr (strictly_ordered agreement)
  have same : (union left right).map Event.ordinal = List.range endOrdinal := by
    apply List.Perm.eq_of_pairwise (le := (· < ·)) ?_ sorted List.pairwise_lt_range
    · apply List.perm_iff_count.mpr
      intro ordinal
      have distinct : ((union left right).map Event.ordinal).Nodup :=
        sorted.imp (fun h => Nat.ne_of_lt h)
      rw [distinct.count, (List.nodup_range).count]
      have member : ordinal ∈ (union left right).map Event.ordinal ↔ ordinal < endOrdinal := by
        rw [coverage, List.mem_map]
        simp only [mem_union, List.mem_append]
      simp only [member, List.mem_range]
    · intro a b _ _ ab ba
      omega
  intro before event after split
  rw [split, List.map_append, List.map_cons] at same
  have nth : (List.range endOrdinal)[before.length]? = some event.ordinal := by
    rw [← same, List.getElem?_append_right (by simp)]
    simp
  have inRange : before.length < endOrdinal := by
    by_cases h : before.length < endOrdinal
    · exact h
    · rw [List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt h))] at nth
      contradiction
  rw [List.getElem?_range inRange] at nth
  exact (Option.some.inj nth).symm

private theorem sum_perm {left right : List Nat} (permutation : left.Perm right) :
    left.sum = right.sum := by
  induction permutation with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding other branch events cannot change a step's input values. Each
    referenced slot already has a producer in the step's normalized history. -/
private theorem local_of_member_history {small big : List Event} {event : Event}
    (smallDistinct : small.Nodup) (bigDistinct : big.Nodup)
    (includes : ∀ a ∈ small, a ∈ big)
    (agreement : ∀ a ∈ big, ∀ b ∈ big, a.ordinal = b.ordinal → a = b)
    (localStep : Local small event) : Local big event := by
  let relevant := fun producer : Event => (producer.outputs.any event.spends)
  have relevantOfBig : ∀ producer ∈ big, relevant producer = true → producer ∈ small := by
    intro producer inBig uses
    obtain ⟨entry, output, used⟩ := List.any_eq_true.mp uses
    have input : entry.1 ∈ event.inputs := by simpa [Event.spends] using used
    obtain ⟨fromSmall, existsSmall, sameRef⟩ := localStep.producers entry.1 input
    obtain ⟨other, inSmall, produced⟩ := List.mem_flatMap.mp existsSmall
    have sameOrdinal := ordinal_of_output produced
    rw [sameRef, ordinal_of_output output] at sameOrdinal
    have same := agreement other (includes other inSmall) producer inBig sameOrdinal.symm
    simpa [same] using inSmall
  have same : (small.filter relevant).Perm (big.filter relevant) := by
    apply List.perm_iff_count.mpr
    intro producer
    rw [(List.filter_sublist.nodup smallDistinct).count, (List.filter_sublist.nodup bigDistinct).count]
    have member : producer ∈ small.filter relevant ↔ producer ∈ big.filter relevant := by
      simp only [List.mem_filter]
      exact ⟨fun ⟨inSmall, uses⟩ => ⟨includes producer inSmall, uses⟩,
        fun ⟨inBig, uses⟩ => ⟨relevantOfBig producer inBig uses, uses⟩⟩
    simp only [member]
  let spent := fun producer : Event => producer.outputs.filter event.spends
  have filtered (events : List Event) :
      (allOutputs events).filter event.spends = (events.filter relevant).flatMap spent := by
    unfold allOutputs
    rw [List.filter_flatMap]
    induction events with
    | nil => rfl
    | cons producer tail ih =>
      cases used : relevant producer with
      | false =>
        have empty : spent producer = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro entry member
          have hit := List.mem_filter.mp member
          exact Bool.false_ne_true (used.symm.trans (List.any_eq_true.mpr ⟨entry, hit.1, hit.2⟩))
        simp only [List.flatMap_cons, List.filter_cons, used, Bool.false_eq_true, ↓reduceIte]
        show spent producer ++ _ = _
        rwa [empty, List.nil_append]
      | true =>
        simp only [List.flatMap_cons, List.filter_cons, used, ↓reduceIte]
        rw [ih]
  have spending : ((allOutputs small).filter event.spends).Perm
      ((allOutputs big).filter event.spends) := by
    rw [filtered, filtered]
    exact same.flatMap_right spent
  refine ⟨localStep.arity, localStep.distinctInputs, localStep.positive, localStep.mintPosition,
    ?_, localStep.earlier, spending.length_eq ▸ localStep.inputCount, ?_⟩
  · intro ref used
    obtain ⟨output, member, rfl⟩ := localStep.producers ref used
    obtain ⟨producer, listed, entry⟩ := List.mem_flatMap.mp member
    exact ⟨output, List.mem_flatMap.mpr ⟨producer, includes producer listed, entry⟩, rfl⟩
  · have sameTotal : total ((allOutputs small).filter event.spends) =
        total ((allOutputs big).filter event.spends) :=
      sum_perm (spending.map Prod.snd)
    rw [← sameTotal]
    exact localStep.conserves

/-- The local monetary checks can be made separately on the two histories. -/
def HistoryLocal (history : List Event) : Prop :=
  ∀ event ∈ history, Local (unique history) event

theorem union_local_of_history {left right : List Event}
    (leftLocal : HistoryLocal left) (rightLocal : HistoryLocal right)
    (agreement : ∀ a ∈ left ++ right, ∀ b ∈ left ++ right, a.ordinal = b.ordinal → a = b)
    {event : Event} (member : event ∈ union left right) : Local (union left right) event := by
  have agreeInUnion : ∀ a ∈ union left right, ∀ b ∈ union left right,
      a.ordinal = b.ordinal → a = b := fun a ha b hb =>
    agreement a (List.mem_append.mpr (mem_union.mp ha)) b (List.mem_append.mpr (mem_union.mp hb))
  rcases mem_union.mp member with ha | hb
  · exact local_of_member_history (unique_nodup left) (union_nodup left right)
      (fun a inside => mem_union.mpr (.inl (mem_unique.mp inside))) agreeInUnion (leftLocal event ha)
  · exact local_of_member_history (unique_nodup right) (union_nodup left right)
      (fun a inside => mem_union.mpr (.inr (mem_unique.mp inside))) agreeInUnion (rightLocal event hb)

private theorem state_step {left right before : List Event} {event : Event} {after : List Event}
    (compat : Compatible left right) (split : union left right = before ++ event :: after) :
    apply (state before) event = some (state (before ++ [event])) := by
  let all := union left right
  have splitAll : all = before ++ event :: after := split
  have eventMem : event ∈ all := by simp [all, split]
  have checked := compat.localChecks event eventMem
  have ordinal := compat.dense before event after split
  have chronology := strictly_ordered compat.agreement
  rw [split] at chronology
  have prior : ∀ e ∈ before, e.ordinal < event.ordinal := by
    intro e he
    exact (List.pairwise_append.mp chronology).2.2 e he event (by simp)
  have future : ∀ e ∈ event :: after, event.ordinal ≤ e.ordinal := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp chronology).2.1).1 e he)
  have priorStable : ∀ ref ∈ event.inputs, (allInputs before).contains ref = false := by
    intro ref used
    cases found : (allInputs before).contains ref with
    | false => rfl
    | true =>
      obtain ⟨e, he, hu⟩ := mem_inputs.mp (List.contains_iff_mem.mp found)
      have earlier := prior e he
      have hne : e ≠ event := by intro h; subst e; omega
      have earlierMem : e ∈ all := by rw [splitAll]; exact List.mem_append_left _ he
      exact False.elim (compat.oneConsumer e earlierMem event eventMem hne ref hu used)
  have noFuture : (allOutputs (event :: after)).filter event.spends = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro output present used
    obtain ⟨e, he, hOut⟩ := List.mem_flatMap.mp present
    have older := checked.earlier output.1 (List.contains_iff_mem.mp used)
    have later := future e he
    rw [ordinal_of_output hOut] at older
    omega
  have spent : (live before).filter event.spends = (allOutputs all).filter event.spends := by
    rw [splitAll, append_outputs, List.filter_append, noFuture, List.append_nil]
    unfold live
    rw [List.filter_filter]
    apply List.filter_congr
    intro output _
    cases h : event.spends output with
    | false => rfl
    | true => simpa using priorStable output.1 (List.contains_iff_mem.mp h)
  have present : (event.inputs.all fun ref => (live before).any fun entry => entry.1 == ref) = true := by
    apply List.all_eq_true.mpr
    intro ref used
    obtain ⟨entry, entryMem, same⟩ := checked.producers ref used
    have inAll : entry ∈ (allOutputs all).filter event.spends :=
      List.mem_filter.mpr ⟨entryMem, by simp [Event.spends, same, used]⟩
    rw [← spent] at inAll
    exact List.any_eq_true.mpr ⟨entry, (List.mem_filter.mp inAll).1, by simp [same]⟩
  have newLive : live (before ++ [event]) =
      (live before).filter (fun entry => !event.spends entry) ++ event.outputs := by
    unfold live
    rw [append_outputs, append_inputs, List.filter_append, List.filter_filter]
    simp only [allInputs, allOutputs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    · apply List.filter_congr
      intro entry _
      simp only [Event.spends, List.contains_append]
      cases (before.flatMap Event.inputs).contains entry.1 <;> cases event.inputs.contains entry.1 <;> rfl
    · apply List.filter_eq_self.mpr
      intro entry produced
      have ord := ordinal_of_output produced
      simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff]
      constructor
      · cases seen : (before.flatMap Event.inputs).contains entry.1 with
        | false => rfl
        | true =>
          obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp seen)
          have h := (compat.localChecks e (by rw [split]; exact List.mem_append_left _ he)).earlier _ hu
          have p := prior e he
          change entry.1.1 < e.ordinal at h
          omega
      · cases seen : event.inputs.contains entry.1 with
        | false => rfl
        | true =>
          have h := checked.earlier _ (List.contains_iff_mem.mp seen)
          change entry.1.1 < event.ordinal at h
          omega
  have mint : (event.action = .mint ↔ before.length = 0 ∧
      (if before = [] then 0 else 100) = 0 ∧ live before = []) := by
    cases before with
    | nil => simpa [ordinal, live, allOutputs] using checked.mintPosition
    | cons first rest =>
      have nonzero : event.ordinal ≠ 0 := by simp [ordinal]
      simp [checked.mintPosition, nonzero]
  unfold apply state
  dsimp only
  rw [ite_eq_left ?_]
  · have issued : (if before = [] then 0 else 100) + event.issuance =
        (if before ++ [event] = [] then 0 else 100) := by
      cases before with
      | nil =>
        have isMint := checked.mintPosition.mpr (by simpa using ordinal)
        simp [Event.issuance, isMint]
      | cons first rest =>
        have nonzero : event.ordinal ≠ 0 := by simp [ordinal]
        have notMint : event.action ≠ .mint := fun h => nonzero (checked.mintPosition.mp h)
        cases action : event.action with
        | mint => exact False.elim (notMint action)
        | pay | split | merge => simp [Event.issuance, action]
    simp [issued, newLive]
  · exact ⟨ordinal, checked.arity, checked.distinctInputs, present, spent ▸ checked.inputCount,
      checked.positive, mint, spent ▸ checked.conserves⟩

private theorem replay_suffix {left right : List Event} (compat : Compatible left right)
    (before after : List Event) (split : union left right = before ++ after) :
    after.foldlM apply (state before) = some (state (union left right)) := by
  induction after generalizing before with
  | nil => simpa using congrArg (some ∘ state) split.symm
  | cons event after ih =>
    rw [List.foldlM_cons, state_step compat split]
    exact ih (before ++ [event]) (by simpa using split)

/-- Deduplicate the input histories, then replay their canonical union.
    Only local producer, chronology, and compatibility conditions are required. -/
theorem compatible_branches_replay {left right : List Event}
    (compat : Compatible left right) :
    (union left right).foldlM apply ⟨0, 0, []⟩ = some (state (union left right)) :=
  replay_suffix compat [] (union left right) rfl

private def splitPrefix := qualificationEvents.take 66
private def leftSuffix := qualificationEvents.filter fun event =>
  [66, 68, 70, 72].contains event.ordinal
private def rightSuffix := qualificationEvents.filter fun event =>
  [67, 69, 71, 73, 74, 75, 76].contains event.ordinal

set_option maxRecDepth 8192 in
/-- Check the no-gap premise directly on the unequal branch fixture. -/
theorem qualification_branch_coverage (ordinal : Nat) :
    ordinal < 77 ↔ ∃ event ∈ (splitPrefix ++ leftSuffix) ++ (splitPrefix ++ rightSuffix),
      event.ordinal = ordinal := by
  let positions := ((splitPrefix ++ leftSuffix) ++ (splitPrefix ++ rightSuffix)).map Event.ordinal
  have complete : (List.range 77).all positions.contains = true := by decide
  have bounded : positions.all (fun n => n < 77) = true := by decide
  rw [← List.mem_map]
  change ordinal < 77 ↔ ordinal ∈ positions
  exact ⟨fun within => by
      have found := List.all_eq_true.mp complete ordinal (List.mem_range.mpr within)
      exact List.contains_iff_mem.mp found, fun member =>
      of_decide_eq_true (List.all_eq_true.mp bounded ordinal member)⟩

set_option maxRecDepth 8192 in
/-- The concrete branch union retains 77 unique pre-Merge events. -/
theorem qualification_branch_union :
    (union (splitPrefix ++ leftSuffix) (splitPrefix ++ rightSuffix)).length = 77 := by
  unfold union
  rw [(List.mergeSort_perm _ _).length_eq]
  decide

/-- A record shared by both histories is present exactly once. -/
theorem shared_record_counted_once {left right : List Event} {event : Event}
    (member : event ∈ left) :
    (union left right).count event = 1 := by
  rw [(union_nodup left right).count]
  simp [mem_union.mpr (.inl member)]

end FormalCash.PCD.CanonicalReplay
