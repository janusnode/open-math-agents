import FullTurnFoldChecker
namespace FullTurnCertificate

def normalizePackDigits : List ℕ → ℕ
  | [] => 0
  | d::rest => d+64*normalizePackDigits rest

theorem normalizePackDigits_getD (digits : List ℕ)
    (bounded : ∀ d∈digits, d<64) (k : ℕ) (hk : k<digits.length) :
    normalizePackDigits digits / 64^k % 64=digits.getD k 0 := by
  induction digits generalizing k with
  | nil => simp at hk
  | cons d rest ih =>
    have hd : d<64 := bounded d List.mem_cons_self
    have hb : ∀ e∈rest, e<64 := fun e he => bounded e (List.mem_cons_of_mem _ he)
    cases k with
    | zero => simp [normalizePackDigits,Nat.mod_eq_of_lt hd]
    | succ k =>
      have hpeel : normalizePackDigits (d::rest)/64=normalizePackDigits rest := by
        simp only [normalizePackDigits]
        omega
      have hdiv : normalizePackDigits (d::rest)/64^(k+1)=
          (normalizePackDigits (d::rest)/64)/64^k := by
        rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 64]
      rw [hdiv,hpeel]
      simpa only [List.getD_cons_succ] using ih hb k (by simpa using hk)

def normalizeOptionDigit {n : ℕ} : Option (Fin n) → ℕ
  | none => 63
  | some u => u.val

def normalizeDecodeDigit {n : ℕ} (d : ℕ) : Option (Fin n) :=
  if h : d<n then some ⟨d,h⟩ else none

def normalizeWord {n : ℕ} (m : Fin 12 → Option (Fin n)) : ℕ :=
  normalizePackDigits (List.ofFn (fun i => normalizeOptionDigit (m i)))

def normalizeUnpackList {n : ℕ} (word : ℕ) : List (Option (Fin n)) :=
  List.ofFn (fun i : Fin 12 => normalizeDecodeDigit ((word >>> (6*i.val))%64))

def normalizeAssignment {n : ℕ} (_hn : n≤63) (m : Fin 12 → Option (Fin n))
    (i : Fin 12) : Option (Fin n) :=
  (normalizeUnpackList (normalizeWord m)).getD i.val none

def normalizeAssignmentDigits {n : ℕ} (_hn : n≤63) (m : Fin 12 → Option (Fin n))
    (i : Fin 12) : Option (Fin n) :=
  normalizeDecodeDigit ((normalizeWord m >>> (6*i.val))%64)

theorem normalizeWord_digit {n : ℕ} (hn : n≤63) (m : Fin 12 → Option (Fin n))
    (i : Fin 12) : (normalizeWord m >>> (6*i.val))%64=normalizeOptionDigit (m i) := by
  have hb : ∀ d∈List.ofFn (fun j : Fin 12 => normalizeOptionDigit (m j)), d<64 := by
    intro d hd
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hd
    rw [←hj]
    cases m j with
    | none => change 63<64; decide
    | some u => have := u.isLt; change u.val<64; omega
  have hh := normalizePackDigits_getD
    (List.ofFn (fun j : Fin 12 => normalizeOptionDigit (m j))) hb i.val (by simp)
  have hget : (List.ofFn (fun j : Fin 12 => normalizeOptionDigit (m j))).getD i.val 0=
      normalizeOptionDigit (m i) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_ofFn]
  rw [hget] at hh
  simpa only [normalizeWord,Nat.shiftRight_eq_div_pow,pow_mul,
    show (2 : ℕ)^6=64 by decide] using hh

theorem normalizeDecode_option {n : ℕ} (hn : n≤63) (o : Option (Fin n)) :
    normalizeDecodeDigit (normalizeOptionDigit o)=o := by
  cases o with
  | none => simp [normalizeOptionDigit,normalizeDecodeDigit,show ¬63<n by omega]
  | some u => simp [normalizeOptionDigit,normalizeDecodeDigit,u.isLt]

theorem normalizeAssignmentDigits_eq {n : ℕ} (hn : n≤63)
    (m : Fin 12 → Option (Fin n)) : normalizeAssignmentDigits hn m=m := by
  funext i
  unfold normalizeAssignmentDigits
  rw [normalizeWord_digit hn m i]
  exact normalizeDecode_option hn (m i)

theorem normalizeAssignment_eq {n : ℕ} (hn : n≤63)
    (m : Fin 12 → Option (Fin n)) : normalizeAssignment hn m=m := by
  funext i
  unfold normalizeAssignment normalizeUnpackList
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_ofFn]
  rw [normalizeWord_digit hn m i]
  exact normalizeDecode_option hn (m i)

def foldNormalized {n : ℕ} {α : Type*} (hn : n≤63)
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := normalizeAssignment hn (mergeAssignment m a)
        if prune (nextS,nextM) then
          foldNormalized hn leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldNormalized_eq {n : ℕ} {α : Type*} (hn : n≤63)
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldNormalized hn leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldNormalized,foldEnumeration,normalizeAssignment_eq]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc]

#print axioms normalizeAssignment_eq
#print axioms normalizeAssignmentDigits_eq
#print axioms foldNormalized_eq
end FullTurnCertificate
