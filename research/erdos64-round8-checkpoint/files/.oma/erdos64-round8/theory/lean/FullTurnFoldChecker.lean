import FullTurnCertificateConsumer
import FullTurnRawPatchBridge
import FullTurnHintInputs
namespace FullTurnCertificate
open SimpleGraph
def foldStates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α) :
    List (PartialState (Fin n)) → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest
theorem foldStates_append {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs ys : List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]
theorem foldStates_flatMap {n : ℕ} {α β : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs : List β) (f : β → List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]
def foldEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldEnumeration leaf prune nextS nextM rest tail else some tail
      else some tail) input
theorem foldEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateStates prune S m faces) input =
      foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateStates,foldEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateStates,foldEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]
theorem evidence_of_foldStates_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)}
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    {states : List (PartialState (Fin n))} {input rest : α}
    (h : foldStates leaf states input=some rest) {state : PartialState (Fin n)}
    (hm : state∈states) : LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail=some rest := by
        simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm
end FullTurnCertificate
