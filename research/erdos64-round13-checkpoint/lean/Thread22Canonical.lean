import Thread22Min
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a : Ring V} {w p n : ℕ}

lemma mask (w i : ℕ) : (w % 4194304).testBit i = (decide (i<22) && w.testBit i) :=
  Nat.testBit_mod_two_pow w 22 i

lemma indexed (w : Word) (r : Pos) (u : Bool) (i : ℕ) :
    (reindex w r u).testBit i = (decide (i<22) &&
      letter w (if u then ↑i+r else r-↑i-1)) := encode_at _ _ _

lemma revN_digits (w n i : ℕ) :
    (revN w n).testBit i = (decide (i<n) && w.testBit (n-1-i)) := by
  induction n generalizing i with
  | zero => simp [revN]
  | succ n ih =>
    rw [revN,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow (w >>> n) 1,
      Nat.testBit_shiftRight]
    cases i with
    | zero => simp
    | succ j =>
      rw [ih]
      simp [show n-1-j=n-(j+1) by omega]

lemma revN_eq (w : Word) : revN w 22 = reindex w 0 false := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [revN_digits,indexed]
  have sub : ∀ x : Fin 22, (-x-1).val = 21-x.val := by decide
  by_cases hi : i<22
  · simp [hi,letter,sub,Fin.val_natCast,Nat.mod_eq_of_lt hi]
  simp [hi]

lemma mask_index (w : Word) : w%4194304 = reindex w 0 true := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask,indexed]
  by_cases h : i<22
  · simp [letter,h,Fin.val_natCast,Nat.mod_eq_of_lt h]
  simp [h]

lemma index_after (w : Word) (r s : Pos) (u : Bool) :
    reindex (reindex w r true) s u = reindex w (s+r) u := by
  unfold reindex
  congr 1
  funext i
  rw [pack_at]
  cases u <;> simp only [Bool.false_eq_true,if_false,if_true] <;> congr 1 <;> abel

lemma reverse_after (w : Word) (s : Pos) :
    reindex (reindex w 0 false) s true = reindex w (-s) false := by
  unfold reindex
  congr 1
  funext i
  rw [pack_at]
  simp only [Bool.false_eq_true,if_false,if_true]
  congr 1
  abel

lemma roll_exact (w : Word) (h : w=w%4194304) (k : ℕ) (hk : k<22) :
    roll w k = reindex w ↑k true := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [roll,mask,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,indexed]
  by_cases lt : i<22
  · simp only [lt,decide_true,Bool.true_and,if_true,letter,← Nat.cast_add,Fin.val_natCast]
    by_cases e : k+i<22
    · rw [add_comm i k,Nat.mod_eq_of_lt e]
      simp [show ¬ i≥22-k by omega]
    have a : w.testBit (k+i)=false := by
      have eq := congrArg (fun v : ℕ => v.testBit (k+i)) h
      simpa [mask,e] using eq
    rw [a,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
      show i+k-22=i-(22-k) by omega]
    simp [show i ≥ 22-k by omega]
  simp [lt]

lemma best_exact (w : Word) (h : w=w%4194304) (n : ℕ) (hn : n<22) :
    (∃ k : ℕ, k ≤ n ∧ best w n = reindex w ↑k true) ∧
    ∀ k : ℕ, k ≤ n → best w n ≤ reindex w ↑k true := by
  induction n with
  | zero =>
    have e : best w 0 = reindex w (↑(0:ℕ)) true := by rw [best,Nat.cast_zero,← mask_index,h.symm]
    exact ⟨⟨0,le_rfl,e⟩,fun k hk => by rw [Nat.eq_zero_of_le_zero hk];exact e.le⟩
  | succ n ih =>
    obtain ⟨⟨k,le,z⟩,lo⟩ := ih (by omega)
    rw [best,roll_exact w h _ hn]
    constructor
    · rcases le_total (best w n) (reindex w ↑(n+1) true) with e|e
      · exact ⟨k,by omega,(min_eq_left e).trans z⟩
      · exact ⟨_,le_rfl,min_eq_right e⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|q
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (lo j (by omega))

lemma canon_exact (w : Word) :
    (∃ r u, canonical w=reindex w r u) ∧
    ∀ r u, canonical w ≤ reindex w r u := by
  have bound (u : Bool) : reindex w 0 u=(reindex w 0 u)%4194304 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [mask,indexed]
    by_cases hi : i<22 <;> simp [hi]
  obtain ⟨⟨k,_,x⟩,lo⟩ := best_exact _ (bound true) 21 (by decide)
  obtain ⟨⟨j,_,y⟩,hi⟩ := best_exact _ (bound false) 21 (by decide)
  rw [index_after,add_zero] at x
  rw [reverse_after] at y
  rw [canonical,mask_index,revN_eq]
  constructor
  · rw [x,y]
    rcases le_total (reindex w ↑k true) (reindex w (-↑j) false) with le|le
    · exact ⟨_,_,min_eq_left le⟩
    · exact ⟨_,_,min_eq_right le⟩
  intro r u
  cases u
  · apply (min_le_right _ _).trans
    simpa [reverse_after] using hi (-r).val (by omega)
  · apply (min_le_left _ _).trans
    simpa [index_after] using lo r.val (by omega)

lemma canonical_shift (w : Word) (r : Pos) : canonical (reindex w r true) = canonical w := by
  obtain ⟨⟨j,u,e⟩,l⟩ := canon_exact w
  obtain ⟨⟨i,v,f⟩,k⟩ := canon_exact (reindex w r true)
  apply le_antisymm
  · rw [e]
    simpa [index_after] using k (j-r) u
  rw [f,index_after]
  exact l _ _

lemma canonical_congr {v w : Word} (h : ∀ i, letter v i = letter w i) :
    canonical v=canonical w := by
  have eq (b : Bool) : reindex v 0 b = reindex w 0 b := by
    unfold reindex
    simp only [h]
  rw [canonical,canonical,mask_index,mask_index,revN_eq,revN_eq,eq,eq]

lemma canonical_is_live [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    (hw : Live G M w) : Live G M (canonical w) := by
  obtain ⟨a,g,h⟩ := hw
  obtain ⟨r,u,e⟩ := (canon_exact w).1
  rw [e]
  cases u
  · exact ⟨_,(g.atIndex r).flip,h.reverse S r⟩
  exact ⟨_,g.atIndex r,h.rotate r⟩

end TwentyTwo.Thread
