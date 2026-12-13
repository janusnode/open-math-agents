import ZigBits

namespace TwentyTwo.Zig

/-- Every admissible parity occurs throughout this central interval. -/
lemma seed (s d e : Bool) {k : ℕ} (lo : 182 ≤ k) (hi : k ≤ 214)
    (par : k%2=toll d e) : Walk 18 s d e k := by
  have chk : ∀ (s d e : Bool) (j : Fin 33), j.val%2=toll d e →
      ((table (2^214) e 18 s).get d).testBit j.val := by decide +kernel
  obtain ⟨z,w,h⟩ := bit_sound (c:=214-k) (d:=d) (s:=s) (e:=e)
    (chk s d e ⟨214-k,by omega⟩ (by dsimp;omega))
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  rwa [show k=z by omega]

lemma interval {n : ℕ} (hn : 18 ≤ n) (s d e : Bool) {k : ℕ}
    (lo : 2*n+146 ≤ k) (hi : k+128 ≤ 19*n) (par : k%2=toll d e) :
    Walk n s d e k := by
  induction n,hn using Nat.le_induction generalizing s d k with
  | base => exact seed s d e (by omega) (by omega) par
  | succ n hn ih =>
    have extend (f : Bool) (a : 2*n+146+turnCost (!s) d f ≤ k)
        (b : k+128 ≤ 19*n+turnCost (!s) d f) : Walk (n+1) s d e k := by
      have p : (k-turnCost (!s) d f)%2=toll f e := by
        cases s <;> cases f <;> cases d <;> cases e <;> simp [turnCost,toll] at par a ⊢ <;> omega
      have w := ih (!s) f (by omega) (by omega) p
      have h := Walk.add (s:=s) (d:=d) w
      rwa [Nat.add_sub_of_le (by omega : turnCost (!s) d f ≤ k)] at h
    by_cases short : k+128 ≤ 19*n+turnCost (!s) d (!s)
    · apply extend (!s) _ short
      simp [turnCost,toll]
      split <;> omega
    apply extend s
    · simp [turnCost,toll] at short ⊢
      split_ifs at short ⊢ <;> omega
    · simp [turnCost,toll]
      split <;> omega

lemma choose_power {c n : ℕ} (hn : 20 ≤ n) (hc : 21 ≤ c) (hd : c ≤ 39) (hp : c%2=1) :
    ∃ k t : ℕ, 2 ≤ t ∧ c+k=2^t ∧ 2*n+146 ≤ k ∧ k+128 ≤ 19*n ∧ k%2=1 := by
  by_cases small : n ≤ 32
  · exact ⟨256-c,8,by decide,by omega,by omega,by omega,by omega⟩
  let b := c+2*n+146
  obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by unfold b;omega : 1 ≤ b) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at qe
  have el : 1 ≤ e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at qe
    unfold b at qe
    omega
  unfold b at pe qe
  refine ⟨2^e*2-c,e+1,by omega,?_,by omega,by omega,by omega⟩
  rw [pow_succ]
  omega

lemma long (L : Layout) (h : 20 ≤ L.m) :
    ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
  have a : ∃ d : Bool, 21 ≤ L.ends d d ∧ L.ends d d ≤ 39 ∧ L.ends d d%2=1 := by
    have := L.left
    have := L.right
    by_cases b : L.x.val+L.y.val ≤ 11
    · exact ⟨false,by simp [Layout.ends,endCost];omega⟩
    · exact ⟨true,by simp [Layout.ends,endCost];omega⟩
  obtain ⟨d,lo,hi,par⟩ := a
  obtain ⟨k,t,ht,eq,kl,kh,p⟩ := choose_power h lo hi par
  exact L.suffices (interval (n:=L.m) (by omega) L.s d d kl kh (by simpa [toll] using p))
    (Or.inr (Or.inr ⟨t,ht,eq⟩))

end TwentyTwo.Zig
