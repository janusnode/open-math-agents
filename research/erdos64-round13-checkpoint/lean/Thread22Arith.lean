import Thread22Spec

namespace TwentyTwo.Thread
open Zig

lemma short_walk (m : ℕ) (h : 0 < m) (s d e : Bool) :
    Walk m s d e (toll d (!s) + m + toll (evenDir s m) e) := by
  induction m,h using Nat.le_induction generalizing s d with
  | base =>
    have w := Walk.add (s:=s) (d:=d) (Walk.empty (!s) (!s) e)
    simpa [turnCost,evenDir] using w
  | succ m _ ih =>
    have w := Walk.add (s:=s) (d:=d) (ih (!s) (!s))
    rw [evenDir_next]
    simpa [turnCost,toll,add_assoc,add_comm,add_left_comm] using w

lemma bounded {m : ℕ} {C : Corner} (_hm : 0 < m) (o : C.okay) (h : Clear m C) : m ≤ 20 := by
  by_contra! big
  let c := C.ends true true
  have low : 2 ≤ c := by
    simp [c,Corner.ends,Corner.front,Corner.back]
    unfold Corner.okay at o;omega
  have high : c ≤ 40 := by
    simp [c,Corner.ends,Corner.front,Corner.back]
    unfold Corner.okay at o
    split <;> omega
  have p : c%2=1 := by
    by_contra! bad
    have w := interval (n:=m) (by omega) true true true (k:=2*m+147)
      (by omega) (by omega) (by simp [toll])
    exact h _ _ _ w (Or.inr (Or.inl (by change (c+_)%2=1;omega)))
  have pick : ∃ k t : ℕ, 2 ≤ t ∧ c+k=2^t ∧ 2*m+146 ≤ k ∧ k+128 ≤ 19*m ∧ k%2=1 := by
    by_cases small : m ≤ 32
    · exact ⟨256-c,8,by decide,by omega,by omega,by omega,by omega⟩
    let b := c+2*m+146
    obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by unfold b;omega : 1 ≤ b) (by decide : 1 < (2:ℕ))
    rw [pow_succ] at qe
    have el : 1 ≤ e := by
      by_contra! u
      rw [show e=0 by omega,pow_zero] at qe
      unfold b at qe
      omega
    unfold b at pe qe
    refine ⟨2^e*2-c,e+1,by omega,?_,by omega,by omega,by omega⟩
    rw [pow_succ]
    omega
  obtain ⟨k,t,ht,eq,lo,hi,par⟩ := pick
  have a := interval (n:=m) (by omega) true true true (k:=k) lo hi (by simpa [toll] using par)
  exact h _ _ _ a (Or.inr (Or.inr ⟨t,ht,eq⟩))

def survives (m : ℕ) (C : Corner) :=
  let test := fun d e => ((table (flags true true) e m true).get d).testBit (C.ends d e)
  C.short m true true % 2 == 0 &&
    !(test false false || test false true || test true false || test true true)

lemma passes {m : ℕ} {C : Corner} (hm : 0 < m) (h : Clear m C) : survives m C := by
  have parity : C.short m true true % 2 = 0 := by
    have no : ¬ C.short m true true % 2=1 :=
      fun b => h _ _ _ (short_walk m hm true true true) (Or.inr (Or.inl b))
    omega
  have miss (d e : Bool) :
      ((table (flags true true) e m true).get d).testBit (C.ends d e) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨z,w,b⟩ := bit_sound hit
    apply h d e z w
    rcases flags_sound b with lt|⟨_,dif⟩|pow
    · exact Or.inl lt
    · exact (dif rfl).elim
    · exact Or.inr (Or.inr pow)
  simp [survives,miss,parity]

end TwentyTwo.Thread
