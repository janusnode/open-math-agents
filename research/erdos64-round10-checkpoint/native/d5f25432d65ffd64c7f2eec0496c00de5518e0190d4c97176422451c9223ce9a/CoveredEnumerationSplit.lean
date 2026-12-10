import CoveredFoldChecker

/-! A prefix decomposition of the complete contact enumeration. Each suffix
can be checked in its own bounded module. All list memberships and exact
prefix frontiers remain kernel proved; there is no unverified search callback. -/
namespace CoveredContact
open OddContact (NextTarget extensionEdges cycleLabel)
section Generic
variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] in
theorem enumerateStates_append (prune : PartialState U → Bool)
    (S : Finset U) (m : Fin 12 → Option U) (hroot : prune (S,m)=true)
    (front back : List (Fin 12 → U)) :
    enumerateStates prune S m (front++back)=
      (enumerateStates prune S m front).flatMap
        (fun state => enumerateStates prune state.1 state.2 back) := by
  induction front generalizing S m with
  | nil => simp only [List.nil_append,enumerateStates,hroot,↓reduceIte,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  | cons A rest ih =>
    simp only [List.cons_append,enumerateStates,List.flatMap_assoc]
    congr 1
    funext p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · simp only [Bool.false_eq_true,↓reduceIte,List.flatMap_nil]
      · simp only [↓reduceIte]
        exact ih _ _ hp
    · simp only [if_neg hc,List.flatMap_nil]

end Generic

def EnumerationEvidence {n : ℕ} (targets : List NextTarget)
    (edges : List (ℕ × ℕ)) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (faces : List (Fin 12 → Fin n)) : Prop :=
  ∀ state∈enumerateStates prune S m faces,
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets

theorem enumerationEvidence_of_checked {n : ℕ} {targets : List NextTarget}
    {edges : List (ℕ × ℕ)} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {m : Fin 12 → Option (Fin n)}
    {faces : List (Fin 12 → Fin n)} {input : List Char}
    (h : checkEnumeration targets edges prune S m faces input=some []) :
    EnumerationEvidence targets edges prune S m faces := by
  intro state hm
  exact leafEvidence_of_exact_enumeration_mem h hm

theorem enumerationEvidence_split {n : ℕ} {targets : List NextTarget}
    {edges : List (ℕ × ℕ)} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {m : Fin 12 → Option (Fin n)}
    {front back : List (Fin 12 → Fin n)}
    (hroot : prune (S,m)=true)
    (hback : ∀ node∈enumerateStates prune S m front,
      EnumerationEvidence targets edges prune node.1 node.2 back) :
    EnumerationEvidence targets edges prune S m (front++back) := by
  intro state hm
  rw [enumerateStates_append _ _ _ hroot] at hm
  obtain ⟨node,hnode,hstate⟩ := List.mem_flatMap.mp hm
  exact hback node hnode state hstate

#print axioms enumerateStates_append
#print axioms enumerationEvidence_split
end CoveredContact
