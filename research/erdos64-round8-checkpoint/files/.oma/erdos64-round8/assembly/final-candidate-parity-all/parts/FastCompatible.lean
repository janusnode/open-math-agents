import FullTurnFoldChecker
namespace FullTurnCertificate

def fastCompatibleAtBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) : Bool :=
  match m i,a i with
  | some u,some v => decide (u=v)
  | some u,none => decide (u∉T)
  | none,some v => decide (v∉S)
  | none,none => true

theorem fastCompatibleAtBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) :
    fastCompatibleAtBool S m T a i=true ↔ CompatibleAt S m T a i := by
  cases hm : m i with
  | none => cases ha : a i <;> simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
  | some u =>
    cases ha : a i with
    | none => simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
    | some v =>
      by_cases huv : u=v
      · subst v
        simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
      · simp [fastCompatibleAtBool,CompatibleAt,hm,ha,huv]

def fastCompatibleBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fastCompatibleAtBool S m T a)

theorem fastCompatibleBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : fastCompatibleBool S m T a=true ↔ Compatible S m T a := by
  constructor
  · intro h i
    exact (fastCompatibleAtBool_iff S m T a i).mp
      (List.all_eq_true.mp h i (by simp))
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    exact (fastCompatibleAtBool_iff S m T a i).mpr (h i)

def foldFastCompatible {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if fastCompatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFastCompatible leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldFastCompatible_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldFastCompatible leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldFastCompatible,foldEnumeration]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · have hb := (fastCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mpr hc
      simp only [if_pos hc,hb,↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · have hb : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p)=false := by
        cases h : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p) with
        | false => rfl
        | true => exact False.elim (hc ((fastCompatibleBool_iff _ _ _ _).mp h))
      simp only [if_neg hc,hb,Bool.false_eq_true,↓reduceIte]

#print axioms fastCompatibleBool_iff
#print axioms foldFastCompatible_eq
end FullTurnCertificate
