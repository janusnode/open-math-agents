import SupportBitsCompatible
namespace FullTurnCertificate

def foldSetEntered {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => leaf (S,m) input
  | A::rest,input =>
      let run := fun sbits tbits =>
        (candidatePatterns A m).foldlM (fun tail p =>
          let a := patternAssignment A p
          if fastSetCompatibleBool sbits tbits m a then
            let nextS := S∪cycleSupport A
            let nextM := mergeAssignment m a
            if prune (nextS,nextM) then
              foldSetEntered leaf prune nextS nextM rest tail else some tail
          else some tail) input
      forceSupportMasks (supportBits S) (supportBits (cycleSupport A)) run


theorem foldSetEntered_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α)
    (entered : prune (S,m)=true) :
    foldSetEntered leaf prune S m faces input=foldSetCompatible leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => simp only [foldSetEntered,foldSetCompatible,entered,↓reduceIte]
  | cons A rest ih =>
    simp only [foldSetEntered,foldSetCompatible,forceSupportMasks_eq]
    congr 1
    funext tail p
    cases hc : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
        m (patternAssignment A p)
    · rfl
    · simp only [↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _ hp

def foldSetNoDoublePrune {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) : Option α :=
  if prune (S,m) then foldSetEntered leaf prune S m faces input
  else foldSetCompatible leaf prune S m faces input

theorem foldSetNoDoublePrune_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldSetNoDoublePrune leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  calc
    foldSetNoDoublePrune leaf prune S m faces input=foldSetCompatible leaf prune S m faces input := by
      cases hp : prune (S,m)
      · simp only [foldSetNoDoublePrune,hp,Bool.false_eq_true,↓reduceIte]
      · simp only [foldSetNoDoublePrune,hp,↓reduceIte]
        exact foldSetEntered_eq leaf prune S m faces input hp
    _=foldEnumeration leaf prune S m faces input := foldSetCompatible_eq leaf prune S m faces input

#print axioms foldSetEntered_eq
#print axioms foldSetNoDoublePrune_eq
end FullTurnCertificate
