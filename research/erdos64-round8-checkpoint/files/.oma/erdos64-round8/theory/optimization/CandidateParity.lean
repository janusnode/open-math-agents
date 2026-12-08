import ParityPrune
import SupportBitsCompatible
namespace FullTurnCertificate
open SimpleGraph

def candidateParity {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (A : Fin 12 → U) : OverlapPattern → Bool
  | none => true
  | some (t,s,_,_) => match lengths anchor (A s) with
    | none => true
    | some d => decide ((d+t.val)%2=1)

theorem patternAssignment_start {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (t s : Fin 12) (flip : Bool) (k : Fin 3) :
    patternAssignment A (some (t,s,flip,k)) t=some (A s) := by
  cases flip <;> simp [patternAssignment,DodecagonTheta.reindex]

theorem mergeAssignment_new_of_compatible {U : Type*} [DecidableEq U]
    {S T : Finset U} {m a : Fin 12 → Option U}
    (compatible : Compatible S m T a) {i : Fin 12} {u : U}
    (ha : a i=some u) : mergeAssignment m a i=some u := by
  cases hm : m i with
  | none => simp only [mergeAssignment,hm,ha]
  | some v =>
    have hv : v=u := by simpa only [CompatibleAt,hm,ha] using (compatible i).1
    simp only [mergeAssignment,hm,hv]

theorem candidateParity_required {U : Type*} [DecidableEq U]
    (anchor : U) (lengths : U → U → Option ℕ) (A : Fin 12 → U)
    (p : OverlapPattern) (S : Finset U) (m : Fin 12 → Option U)
    (compatible : Compatible S m (cycleSupport A) (patternAssignment A p))
    (passed : parityPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true) :
    candidateParity anchor lengths A p=true := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    have hm := mergeAssignment_new_of_compatible compatible (patternAssignment_start A t s flip k)
    have ht := List.all_eq_true.mp passed t (by simp)
    cases hr : lengths anchor (A s) with
    | none => simp only [candidateParity,hr]
    | some d => simpa only [candidateParity,hm,hr] using ht

def foldParityCandidates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) :
    List (Fin 12 → Fin n) → α → Option α
  | [],input => if parityArcPrune anchor lengths (S,m) then leaf (S,m) input else some input
  | A::rest,input =>
      let run := fun sbits tbits => (candidatePatterns A m).foldlM (fun tail p =>
        if candidateParity anchor lengths A p then
          let a := patternAssignment A p
          if fastSetCompatibleBool sbits tbits m a then
            let nextS := S∪cycleSupport A
            let nextM := mergeAssignment m a
            if parityArcPrune anchor lengths (nextS,nextM) then
              foldParityCandidates leaf anchor lengths nextS nextM rest tail else some tail
          else some tail
        else some tail) input
      forceSupportMasks (supportBits S) (supportBits (cycleSupport A)) run

theorem foldParityCandidates_eq_set {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (faces : List (Fin 12 → Fin n)) (input : α) :
    foldParityCandidates leaf anchor lengths S m faces input=
      foldSetCompatible leaf (parityArcPrune anchor lengths) S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldParityCandidates,foldSetCompatible,forceSupportMasks_eq]
    congr 1
    funext tail p
    cases hcp : candidateParity anchor lengths A p
    · simp only [Bool.false_eq_true,↓reduceIte]
      cases hcomp : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)
      · rfl
      · simp only [↓reduceIte]
        cases hp : parityArcPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
        · rfl
        · have hcompatible := (fastSetCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mp hcomp
          have hh : parityPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true ∧
              literalArcPrune lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true := by
            simpa only [parityArcPrune,Bool.and_eq_true] using hp
          have hc := candidateParity_required anchor lengths A p S m hcompatible hh.1
          rw [hcp] at hc
          contradiction
    · simp only [↓reduceIte]
      cases hcomp : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)
      · rfl
      · simp only [↓reduceIte]
        cases hp : parityArcPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
        · rfl
        · exact ih _ _ _

theorem foldParityCandidates_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (faces : List (Fin 12 → Fin n)) (input : α) :
    foldParityCandidates leaf anchor lengths S m faces input=
      foldEnumeration leaf (parityArcPrune anchor lengths) S m faces input :=
  (foldParityCandidates_eq_set leaf anchor lengths S m faces input).trans
    (foldSetCompatible_eq leaf (parityArcPrune anchor lengths) S m faces input)

#print axioms candidateParity_required
#print axioms foldParityCandidates_eq
end FullTurnCertificate
