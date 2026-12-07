import FullTurnFusedChecker

/-! Exact four-case compatibility avoids redundant membership tests when two
assigned contacts agree. This changes evaluation only, never admissibility. -/
namespace FullTurnCertificate

def compatibleAtBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) : Bool :=
  match m i,a i with
  | none,none => true
  | some u,none => decide (u∉T)
  | none,some v => decide (v∉S)
  | some u,some v => decide (u=v)

theorem compatibleAtBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) :
    compatibleAtBool S m T a i=true ↔ CompatibleAt S m T a i := by
  cases hm : m i with
  | none => cases ha : a i <;> simp [compatibleAtBool,CompatibleAt,hm,ha]
  | some u =>
    cases ha : a i with
    | none => simp [compatibleAtBool,CompatibleAt,hm,ha]
    | some v =>
      simp only [compatibleAtBool,hm,ha,decide_eq_true_eq,CompatibleAt]
      constructor
      · intro h
        subst v
        simp
      · exact fun h => h.1

def compatibleBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (compatibleAtBool S m T a)

theorem compatibleBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : compatibleBool S m T a=true ↔ Compatible S m T a := by
  simp only [compatibleBool,List.all_eq_true,compatibleAtBool_iff,Compatible]
  constructor
  · exact fun h i => h i (by simp)
  · exact fun h i _ => h i

def checkFastEnumeration {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → List Char → Option (List Char)
  | [],input => if prune (S,m) then
      checkLeaf targets (extensionEdges edges (cycleLabel m)) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if compatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          checkFastEnumeration targets edges prune nextS nextM rest tail else some tail
      else some tail) input

theorem checkFastEnumeration_eq {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List Char) :
    checkFastEnumeration targets edges prune S m faces input =
      checkEnumeration targets edges prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [checkFastEnumeration,checkEnumeration,compatibleBool_iff]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc]

#print axioms compatibleAtBool_iff
#print axioms compatibleBool_iff
#print axioms checkFastEnumeration_eq
end FullTurnCertificate
