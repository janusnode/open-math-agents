import FastCompatible
namespace FullTurnCertificate

def foldEntered {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => leaf (S,m) input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if fastCompatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldEntered leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldEntered_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α)
    (entered : prune (S,m)=true) :
    foldEntered leaf prune S m faces input=foldFastCompatible leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => simp only [foldEntered,foldFastCompatible,entered,↓reduceIte]
  | cons A rest ih =>
    simp only [foldEntered,foldFastCompatible]
    congr 1
    funext tail p
    cases hc : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p)
    · rfl
    · simp only [↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _ hp

def foldNoDoublePrune {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) : Option α :=
  if prune (S,m) then foldEntered leaf prune S m faces input
  else foldFastCompatible leaf prune S m faces input

theorem foldNoDoublePrune_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldNoDoublePrune leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  calc
    foldNoDoublePrune leaf prune S m faces input=foldFastCompatible leaf prune S m faces input := by
      cases hp : prune (S,m)
      · simp only [foldNoDoublePrune,hp,Bool.false_eq_true,↓reduceIte]
      · simp only [foldNoDoublePrune,hp,↓reduceIte]
        exact foldEntered_eq leaf prune S m faces input hp
    _=foldEnumeration leaf prune S m faces input := foldFastCompatible_eq leaf prune S m faces input

#print axioms foldEntered_eq
#print axioms foldNoDoublePrune_eq
end FullTurnCertificate
