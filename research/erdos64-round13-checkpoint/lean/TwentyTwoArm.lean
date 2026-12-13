import TwentyTwoHub
/-!
# One side of the four-face perimeter

Starting at vertex zero of the base cycle, travel to vertex twenty-one,
replace a common interval by its complementary arc on the outer cycle,
and continue backward to the other end of the central interval.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
open Any
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

/-- A downward half-open arc. The start may be 22, meaning vertex 0. -/
private lemma down (gc : Good G c) {lo hi : ℕ} (hl : lo < hi) (hh : hi ≤ 22) :
    ∃ P : Route G, P.n=hi-lo ∧ P.v 0=c ↑hi ∧ P.last=c ↑lo ∧
      ∀ t, P.sees t → ∃ i : ℕ, lo < i ∧ i ≤ hi ∧ c ↑i=t := by
  let P : Route G := {
    n := hi-lo
    pos := by omega
    v := fun i => c ↑(hi-i : ℕ)
    step := by
      intro i h
      rw [show hi-i=hi-(i+1)+1 by omega,Nat.cast_succ]
      exact (gc.step _).symm
    inj := by
      intro i j h k e
      have w := congrArg Fin.val (gc.inj e)
      rw [Fin.val_natCast,Fin.val_natCast] at w
      omega
  }
  refine ⟨P,rfl,rfl,?_,?_⟩
  · change c ↑(hi-(hi-lo):ℕ)=c ↑lo
    rw [show hi-(hi-lo)=lo by omega]
  · rintro _ ⟨i,h,rfl⟩
    change i < hi-lo at h
    exact ⟨hi-i,by omega,by omega,rfl⟩

lemma arm (hg : Girth G) (gb : Good G b) (h : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 10) (hy : 0<y) (hy' : y ≤ 10) :
    ∃ P : Route G, P.n=44-x-2*y ∧ P.v 0=b 0 ∧ P.last=b ↑x ∧ ¬P.sees P.last ∧
      ∀ t, P.sees t → (t=b 0 ∨ ∃ i : Fin 22, x < i.val ∧ b i=t) ∨ t ∈ Set.range a := by
  obtain ⟨U,hU,hU0,hUe,u⟩ := down gb (by decide : 21<22) le_rfl
  obtain ⟨W,hW,hW0,hWe,w⟩ := down h.gb (show y<22 by omega) le_rfl
  obtain ⟨T,hT,hT0,hTe,t⟩ := down gb (show x<21-y by omega) (by omega)
  have u0 : U.v 0=b 0 := hU0
  have us (v : V) (hv : U.sees v) : v=b 0 := by
    obtain ⟨i,hi,hi',rfl⟩ := u v hv
    rw [show i=22 by omega]
    rfl
  have f0 : b 21=a 0 := h.h0
  have ws (v : V) (hv : W.sees v) : v ∈ Set.range a := by
    obtain ⟨i,_,_,rfl⟩ := w v hv
    exact ⟨_,rfl⟩
  have cross (i : Fin 22) (e : W.sees (b i)) : i=21 := by
    obtain ⟨j,hj,hj',e⟩ := w _ e
    by_cases h20 : j=22
    · subst j
      exact gb.inj (e.symm.trans f0.symm)
    have h' := h.symm.only hg hy hy' (j := 21-i)
      (by simpa [wing_eq] using e : a ↑j=wing b (21-i))
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have ts (v : V) (hv : T.sees v) : ∃ i : Fin 22, x < i.val ∧ i.val < 21 ∧ b i=v := by
    obtain ⟨i,hi,hi',e⟩ := t v hv
    have val : (↑i:Fin 22).val=i := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact ⟨_,by omega,by omega,e⟩
  have e0 : U.last=W.v 0 := hUe.trans (f0.trans hW0.symm)
  have e1 : W.last=T.v 0 := by
    rw [hWe,hT0,← h.he,wing_eq]
    apply congrArg b
    symm
    apply eq_sub_iff_add_eq.mpr
    rw [← Nat.cast_add,Nat.sub_add_cancel (by omega)]
    rfl
  obtain ⟨L,hL,hL0,_,hLe,l⟩ := two_routes U W e0 (by
    intro v hu hw
    rw [us v hu] at hw
    exact (by decide : (0:Fin 22) ≠ 21) (cross 0 hw))
  obtain ⟨P,hP,hP0,_,hPe,p⟩ := two_routes L T (hLe.trans e1) (by
    intro v hl ht
    obtain ⟨i,hi,hi',rfl⟩ := ts v ht
    rcases (l _).mp hl with hu|hw
    · have := gb.inj (us _ hu)
      omega
    · have := cross i hw
      omega)
  have he := hPe.trans hTe
  refine ⟨P,by omega,hP0.trans (hL0.trans u0),he,?_,?_⟩
  · rw [he]
    intro hv
    have vv : (↑x:Fin 22).val=x := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    rcases (p _).mp hv with hl|ht
    · rcases (l _).mp hl with hu|hw
      · have := gb.inj (us _ hu)
        omega
      · have := cross ↑x hw
        omega
    · obtain ⟨i,hi,_,ei⟩ := ts _ ht
      have := gb.inj ei
      omega
  · intro v hv
    rcases (p _).mp hv with hl|ht
    · rcases (l _).mp hl with hu|hw
      · exact Or.inl (Or.inl (us _ hu))
      · exact Or.inr (ws _ hw)
    · obtain ⟨i,hi,_,ei⟩ := ts v ht
      exact Or.inl (Or.inr ⟨i,hi,ei⟩)

theorem chain64 (hg : Girth G) (mid : Hub G b c x)
    (left : Hub G (wing b) a y) (right : Hub G (wing c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=12) (ux : x ≤ 10) (uy : y ≤ 10) (uz : z ≤ 10)
    (ac : Disjoint (Set.range a) (Set.range c))
    (bd : Disjoint (Set.range b) (Set.range d))
    (ad : Disjoint (Set.range a) (Set.range d)) : cycleGraph 64 ⊑ G := by
  obtain ⟨P,hP,hP0,hPe,hP',p⟩ := arm hg mid.ga left hx (by omega) hy (by omega)
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm hg mid.gb right hx (by omega) hz (by omega)
  rw [show 64=P.n+Q.n by omega]
  apply P.parallel Q (hP0.trans (mid.h0.trans hQ0.symm))
    (hPe.trans (mid.he.trans hQe.symm)) hP' hQ' _ (by omega)
  intro v hv hv'
  rw [hP0]
  rcases p v hv with (u|⟨i,hi,ei⟩)|u
  · exact u
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (hi.not_ge (mid.only hg hx (by omega) (ei.trans ej.symm))).elim
    · exact (Set.disjoint_left.mp bd ⟨i,ei⟩ w).elim
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (Set.disjoint_left.mp ac u ⟨j,ej⟩).elim
    · exact (Set.disjoint_left.mp ad u w).elim

end TwentyTwo
#print axioms TwentyTwo.chain64
