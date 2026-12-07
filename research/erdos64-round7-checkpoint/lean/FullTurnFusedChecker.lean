import FullTurnRawFastCertificate

/-! A fused evaluator with exactly the original ordered leaf-consumer meaning.
It avoids constructing an enumerated list only to traverse it again. -/
namespace FullTurnCertificate

theorem checkStates_append {n : ℕ} (targets : List NextTarget)
    (edges : List (ℕ × ℕ)) (xs ys : List (PartialState (Fin n))) (input : List Char) :
    checkStates targets edges (xs++ys) input =
      (checkStates targets edges xs input).bind (checkStates targets edges ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,checkStates]
    cases h : checkLeaf targets (extensionEdges edges (cycleLabel x.2)) input <;>
      simp [ih]

theorem checkStates_flatMap {n : ℕ} {α : Type*} (targets : List NextTarget)
    (edges : List (ℕ × ℕ)) (xs : List α) (f : α → List (PartialState (Fin n)))
    (input : List Char) :
    checkStates targets edges (xs.flatMap f) input =
      xs.foldlM (fun tail x => checkStates targets edges (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,checkStates_append,List.foldlM_cons]
    cases h : checkStates targets edges (f x) input <;> simp [ih]

def checkEnumeration {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → List Char → Option (List Char)
  | [],input => if prune (S,m) then
      checkLeaf targets (extensionEdges edges (cycleLabel m)) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          checkEnumeration targets edges prune nextS nextM rest tail else some tail
      else some tail) input

theorem checkEnumeration_eq {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List Char) :
    checkStates targets edges (enumerateStates prune S m faces) input =
      checkEnumeration targets edges prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateStates,checkEnumeration]
    cases prune (S,m) <;> simp [checkStates]
  | cons A rest ih =>
    simp only [enumerateStates,checkEnumeration,checkStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,checkStates]

#print axioms checkStates_append
#print axioms checkStates_flatMap
#print axioms checkEnumeration_eq
end FullTurnCertificate
