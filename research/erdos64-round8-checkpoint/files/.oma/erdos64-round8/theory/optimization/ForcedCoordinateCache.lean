import CoordinateCache
namespace FullTurnCertificate

def decodeForcedCoordinate (word : ℕ) (i : Fin 12) : Option (Fin 12) :=
  let j := (word >>> (4*i.val))%16
  if h : j<12 then some ⟨j,h⟩ else none

def forcedPatternCoordinates (p : OverlapPattern) : Fin 12 → Option (Fin 12) :=
  match (coordinateCacheWord >>> (48*coordinatePatternIndex p))%281474976710656 with
  | 0 => fun i => decodeForcedCoordinate 0 i
  | word+1 => fun i => decodeForcedCoordinate (word+1) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem forcedPatternCoordinates_correct : ∀ (p : OverlapPattern) (i : Fin 12),
    forcedPatternCoordinates p i=patternAssignment (fun j : Fin 12 => j) p i := by
  decide +kernel

def forcedPatternAssignment {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) : Option U :=
  (forcedPatternCoordinates p i).map A

theorem forcedPatternAssignment_eq {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (p : OverlapPattern) : forcedPatternAssignment A p=patternAssignment A p := by
  funext i
  unfold forcedPatternAssignment
  rw [forcedPatternCoordinates_correct p i]
  exact patternAssignment_coordinate_map A p i

def foldForcedCoordinates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := forcedPatternAssignment A p
      if fastCompatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldForcedCoordinates leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldForcedCoordinates_eq_fast {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldForcedCoordinates leaf prune S m faces input=foldFastCompatible leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldForcedCoordinates,foldFastCompatible,forcedPatternAssignment_eq]
    congr 1
    funext tail p
    cases hc : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p)
    · rfl
    · simp only [↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _

theorem foldForcedCoordinates_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldForcedCoordinates leaf prune S m faces input=foldEnumeration leaf prune S m faces input :=
  (foldForcedCoordinates_eq_fast leaf prune S m faces input).trans
    (foldFastCompatible_eq leaf prune S m faces input)

#print axioms forcedPatternCoordinates_correct
#print axioms foldForcedCoordinates_eq
end FullTurnCertificate
