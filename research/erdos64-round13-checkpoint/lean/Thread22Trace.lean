import Thread22Layout
open SimpleGraph Function Finset
namespace TwentyTwo.Thread
open ZigRoute
variable {V : Type} {G : SimpleGraph V}

def Indexed (P : Route G) (f : ℕ → Route G) (n : ℕ) :=
  ∀ i, i ≤ n → ∀ j, j ≤ (f i).n →
    (∑ k ∈ range i, (f k).n)+j ≤ P.n ∧ P.v ((∑ k ∈ range i, (f k).n)+j)=(f i).v j

lemma combine (A B : Route G) (h : A.last = B.v 0)
    (apart : ∀ x, A.sees x → ¬ B.sees x) :
    ∃ P : Route G, P.n = A.n+B.n ∧ P.v 0 = A.v 0 ∧ P.v 1 = A.v 1 ∧
      P.last = B.last ∧ (∀ i, i ≤ A.n → P.v i=A.v i) ∧
      (∀ i, P.v (A.n+i)=B.v i) ∧ ∀ x, P.sees x ↔ A.sees x ∨ B.sees x := by
  let v := fun i => if i < A.n then A.v i else B.v (i-A.n)
  have ha (i : ℕ) (hi : i ≤ A.n) : v i = A.v i := by
    rcases hi.eq_or_lt with rfl|hlt
    · simp [v,← h,Route.last]
    · simp [v,hlt]
  have hb (i : ℕ) (hi : A.n ≤ i) : v i = B.v (i-A.n) :=
    if_neg (not_lt.mpr hi)
  have hA := A.pos
  have hB := B.pos
  have hs (i : ℕ) (hi : i < A.n+B.n) : G.Adj (v i) (v (i+1)) := by
    by_cases h' : i < A.n
    · rw [ha i h'.le,ha _ h']
      exact A.step i h'
    rw [hb i (by omega),hb _ (by omega),show i+1-A.n=i-A.n+1 by omega]
    exact B.step _ (by omega)
  have hmix (i j : ℕ) (hi : i < A.n) (hj : A.n ≤ j) (he : j < A.n+B.n) : v i ≠ v j := by
    rw [ha _ hi.le,hb _ hj]
    exact fun eq => apart (A.v i) ⟨i,hi,rfl⟩ ⟨j-A.n,by omega,eq.symm⟩
  have hinj (i j : ℕ) (hi : i < A.n+B.n) (hj : j < A.n+B.n) (he : v i = v j) : i = j := by
    by_cases h1 : i < A.n <;> by_cases h2 : j < A.n
    · rw [ha _ h1.le,ha _ h2.le] at he
      exact A.inj i j h1 h2 he
    · exact (hmix i j h1 (by omega) hj he).elim
    · exact (hmix j i h2 (by omega) hi he.symm).elim
    · rw [hb i (by omega),hb j (by omega)] at he
      have := B.inj _ _ (by omega) (by omega) he
      omega
  let P : Route G := ⟨A.n+B.n,v,by omega,hs,hinj⟩
  refine ⟨P,rfl,ha 0 (by omega),ha 1 hA,?_,ha,?_,?_⟩
  · change v (A.n+B.n) = B.v B.n
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · intro i
    change v (A.n+i)=B.v i
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · intro x
    change (∃ i, i < A.n+B.n ∧ v i = x) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases he : i < A.n
      · exact Or.inl ⟨i,he,(ha i he.le).symm⟩
      · exact Or.inr ⟨i-A.n,by omega,(hb i (by omega)).symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,ha i hi.le⟩
      · exact ⟨A.n+i,by omega,by rw [hb _ (by omega),Nat.add_sub_cancel_left]⟩

lemma concatenate (f : ℕ → Route G) (n : ℕ)
    (next : ∀ i, i < n → (f i).last = (f (i+1)).v 0)
    (apart : ∀ i j, i < j → j ≤ n → ∀ x, (f i).sees x → ¬ (f j).sees x) :
    ∃ P : Route G, P.n = ∑ i ∈ range (n+1), (f i).n ∧ P.v 0 = (f 0).v 0 ∧
      P.v 1 = (f 0).v 1 ∧ P.last = (f n).last ∧ Indexed P f n ∧
      ∀ x, P.sees x ↔ ∃ i, i ≤ n ∧ (f i).sees x := by
  induction n with
  | zero => exact ⟨f 0,by simp,rfl,rfl,rfl,by simp [Indexed],fun x => by simp⟩
  | succ n ih =>
    obtain ⟨A,hn,h0,h1,he,pieces,hv⟩ := ih (fun i hi => next i (by omega))
      (fun i j hij hj => apart i j hij (by omega))
    have hd (x : V) (hx : A.sees x) : ¬ (f (n+1)).sees x := by
      obtain ⟨i,hi,hx⟩ := (hv x).mp hx
      exact apart i _ (by omega) le_rfl x hx
    obtain ⟨P,hP,hP0,hP1,hPe,ha,hb,hPv⟩ :=
      combine A (f (n+1)) (he.trans (next n (Nat.lt_succ_self n))) hd
    refine ⟨P,by rw [sum_range_succ,hP,hn],hP0.trans h0,hP1.trans h1,hPe,?_,?_⟩
    · intro i hi j hj
      rcases hi.eq_or_lt with rfl|lt
      · rw [← hn,hb]
        exact ⟨by omega,rfl⟩
      obtain ⟨size,u⟩ := pieces i (by omega) j hj
      rw [ha _ size,u]
      exact ⟨by omega,rfl⟩
    intro x
    rw [hPv,hv]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl|hl
      · exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

lemma good_wrap (P : Route G) (h : P.last=P.v 0) (e : P.n=22) :
    Good G (fun i => P.v i.val) := by
  refine ⟨fun i j he => Fin.ext (P.inj _ _ (by omega) (by omega) he),?_⟩
  intro i
  have hi := P.step i.val (by omega)
  rw [Fin.val_add, show (1 : Pos).val = 1 by decide]
  by_cases hc : i.val+1 < 22
  · rwa [Nat.mod_eq_of_lt hc]
  · rw [show i.val+1 = 22 by omega,Nat.mod_self]
    rw [show i.val+1 = P.n by omega] at hi
    exact (show P.v P.n = P.v 0 from h) ▸ hi

variable {L : Layout} {f : ℕ → Ring V}
namespace ArrayRing
variable (H : ArrayRing G L f) (D : ℕ → Bool)

lemma assembled (hg : Girth G) :
    ∃ P : Route G, P.n=L.total D ∧ P.last=P.v 0 ∧ Indexed P (H.path D) (L.m+1) := by
  obtain ⟨P,hn,hs,_,he,pieces,_⟩ := concatenate (H.path D) (L.m+1)
    (fun i lt => by
      have u := H.touch D i lt.le
      rwa [show L.next i = i+1 from if_neg lt.ne] at u)
    (H.apart D hg)
  have join : (H.path D (L.m+1)).last = (H.path D 0).v 0 := by
    have u := H.touch D (L.m+1) le_rfl
    rwa [show L.next (L.m+1) = 0 from if_pos rfl] at u
  exact ⟨P,hn,he.trans (join.trans hs.symm),pieces⟩

include H
lemma clear (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no : ¬ Zig.Power G) :
    Clear L.m L.C := by
  intro d e z w bad
  obtain ⟨D,hd,he,hz⟩ := w.dirs
  obtain ⟨P,hn,close,_⟩ := H.assembled D hg
  have lo : 3 ≤ P.n := by
    have k := L.hm
    rw [hn,Layout.total]
    calc
      3 ≤ L.m+2 := by omega
      _ = ∑ _i ∈ range (L.m+2), 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => (L.form D i).bounds.1)
  have cyc := P.cycle close lo
  rw [L.value,hd,he,hz] at hn
  rw [← hn] at bad
  rcases bad with lt|par|⟨k,hk,eq⟩
  · exact hg _ lo lt cyc
  · exact odd (P.n/2) (by omega) (by rwa [show 2*(P.n/2)+1=P.n by omega])
  · exact no ⟨k,hk,eq ▸ cyc⟩

end ArrayRing
end TwentyTwo.Thread
