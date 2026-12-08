import FastCompatible
import EdgeBitCache
namespace FullTurnCertificate

def supportBits {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  letI : Std.Commutative (fun a b : ℕ => a ||| b) := ⟨Nat.or_comm⟩
  letI : Std.Associative (fun a b : ℕ => a ||| b) := ⟨Nat.or_assoc⟩
  S.fold (fun a b => a ||| b) 0 (fun u => (1 : ℕ) <<< u.val)

theorem supportBits_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (supportBits S).testBit u.val=true ↔ u∈S := by
  induction S using Finset.induction_on with
  | empty => simp [supportBits]
  | @insert a S ha ih =>
    have hs : supportBits (insert a S)=((1 : ℕ) <<< a.val) ||| supportBits S := by
      simp only [supportBits,Finset.fold_insert ha]
    rw [hs,Nat.testBit_or]
    simp only [Bool.or_eq_true,shiftOne_bit,ih,Finset.mem_insert,Fin.ext_iff]
    exact or_congr eq_comm Iff.rfl

theorem supportBits_not_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (supportBits S).testBit u.val=false ↔ u∉S := by
  have h := supportBits_mem S u
  cases hb : (supportBits S).testBit u.val <;> simp_all

def fastSetCompatibleAtBool {n : ℕ} (sbits tbits : ℕ)
    (m a : Fin 12 → Option (Fin n)) (i : Fin 12) : Bool :=
  match m i,a i with
  | some u,some v => u.val==v.val
  | some u,none => !tbits.testBit u.val
  | none,some v => !sbits.testBit v.val
  | none,none => true

theorem fastSetCompatibleAtBool_iff {n : ℕ} (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (T : Finset (Fin n))
    (a : Fin 12 → Option (Fin n)) (i : Fin 12) :
    fastSetCompatibleAtBool (supportBits S) (supportBits T) m a i=true ↔ CompatibleAt S m T a i := by
  cases hm : m i with
  | none =>
    cases ha : a i <;>
      simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,supportBits_not_mem]
  | some u =>
    cases ha : a i with
    | none => simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,supportBits_not_mem]
    | some v =>
      by_cases huv : u=v
      · subst v
        simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha]
      · have hval : u.val≠v.val := fun h => huv (Fin.ext h)
        simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,huv,hval]

def fastSetCompatibleBool {n : ℕ} (sbits tbits : ℕ)
    (m a : Fin 12 → Option (Fin n)) : Bool :=
  (List.finRange 12).all (fastSetCompatibleAtBool sbits tbits m a)

theorem fastSetCompatibleBool_iff {n : ℕ} (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (T : Finset (Fin n))
    (a : Fin 12 → Option (Fin n)) :
    fastSetCompatibleBool (supportBits S) (supportBits T) m a=true ↔ Compatible S m T a := by
  constructor
  · intro h i
    exact (fastSetCompatibleAtBool_iff S m T a i).mp
      (List.all_eq_true.mp h i (by simp))
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    exact (fastSetCompatibleAtBool_iff S m T a i).mpr (h i)

def forceSupportMasks {β : Type*} (sbits tbits : ℕ) (run : ℕ → ℕ → β) : β :=
  match sbits,tbits with
  | 0,0 => run 0 0
  | 0,t+1 => run 0 (t+1)
  | s+1,0 => run (s+1) 0
  | s+1,t+1 => run (s+1) (t+1)

theorem forceSupportMasks_eq {β : Type*} (sbits tbits : ℕ) (run : ℕ → ℕ → β) :
    forceSupportMasks sbits tbits run=run sbits tbits := by
  cases sbits <;> cases tbits <;> rfl

def foldSetCompatible {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input =>
      let run := fun sbits tbits =>
        (candidatePatterns A m).foldlM (fun tail p =>
          let a := patternAssignment A p
          if fastSetCompatibleBool sbits tbits m a then
            let nextS := S∪cycleSupport A
            let nextM := mergeAssignment m a
            if prune (nextS,nextM) then
              foldSetCompatible leaf prune nextS nextM rest tail else some tail
          else some tail) input
      forceSupportMasks (supportBits S) (supportBits (cycleSupport A)) run

theorem foldSetCompatible_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldSetCompatible leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldSetCompatible,forceSupportMasks_eq,foldEnumeration]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · have hb := (fastSetCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mpr hc
      simp only [if_pos hc,hb,↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · have hb : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)=false := by
        cases h : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
            m (patternAssignment A p) with
        | false => rfl
        | true => exact False.elim (hc ((fastSetCompatibleBool_iff _ _ _ _).mp h))
      simp only [if_neg hc,hb,Bool.false_eq_true,↓reduceIte]

#print axioms supportBits_mem
#print axioms fastSetCompatibleBool_iff
#print axioms foldSetCompatible_eq
end FullTurnCertificate
