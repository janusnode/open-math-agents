import NormalizedAssignment
namespace FullTurnCertificate

def normalizeAssignmentDirect {n : ℕ} (_hn : n≤63) (m : Fin 12 → Option (Fin n)) :
    Fin 12 → Option (Fin n) :=
  match normalizeWord m with
  | 0 => fun _ => normalizeDecodeDigit 0
  | word+1 => fun i => normalizeDecodeDigit (((word+1) >>> (6*i.val))%64)

theorem normalizeAssignmentDirect_eq {n : ℕ} (hn : n≤63)
    (m : Fin 12 → Option (Fin n)) : normalizeAssignmentDirect hn m=m := by
  have heq : normalizeAssignmentDirect hn m=normalizeAssignmentDigits hn m := by
    funext i
    unfold normalizeAssignmentDirect normalizeAssignmentDigits
    cases hw : normalizeWord m <;> simp
  exact heq.trans (normalizeAssignmentDigits_eq hn m)

def foldNormalizedAccepted {n : ℕ} {α : Type*} (hn : n≤63)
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
          foldNormalizedAccepted hn leaf prune nextS (normalizeAssignmentDirect hn nextM) rest tail
        else some tail
      else some tail) input

theorem foldNormalizedAccepted_eq {n : ℕ} {α : Type*} (hn : n≤63)
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldNormalizedAccepted hn leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldNormalizedAccepted,foldEnumeration,normalizeAssignmentDirect_eq]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc]

#print axioms normalizeAssignmentDirect_eq
#print axioms foldNormalizedAccepted_eq
end FullTurnCertificate
