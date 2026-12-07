import ThetaThreeSelection

/-! A clean theta3 with an uncovered turn gives theta5 or C32.  The theorem
does not close the fully covered-turn theta3 case. -/
namespace ThetaThreeUncovered
open SimpleGraph Function ThetaThreeMatching ThetaThreeGeometry ThetaThreeSelection
open Fin.NatCast

theorem cycle32_of_opposite_sides {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G) (hdeg : ∀ v, G.degree v≤3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C A B : (cycleGraph 12).Copy G)
    (hA0 : C 0∈Set.range A) (hA1 : C 1∈Set.range A)
    (hnA11 : C 11∉Set.range A) (hnA2 : C 2∉Set.range A)
    (hB2 : C 2∈Set.range B) (hB3 : C 3∈Set.range B)
    (hnB1 : C 1∉Set.range B) (hnB4 : C 4∉Set.range B) : cycleGraph 32 ⊑ G := by
  obtain ⟨a,ha0,ha1,haR,haOnly⟩ := align_side hdeg hmin C A hA0 hA1 hnA11 hnA2
  let r := DodecagonTheta.reparam C 2 false
  have hrR : Set.range r=Set.range C := DodecagonTheta.range_reparam C 2 false
  obtain ⟨b,hb0,hb1,hbR,hbOnly⟩ := align_side hdeg hmin r B hB2 hB3 hnB1 hnB4
  have hb0' : b 0=C 2 := hb0
  have hb1' : b 1=C 3 := hb1
  have hd : Disjoint (Set.range a) (Set.range b) := by
    apply outer_disjoint hm hdeg hvt hmin hbip hno5 a b
      (show C 1∈Set.range a from ⟨1,ha1⟩) (show C 2∈Set.range b from ⟨0,hb0'⟩)
      (C.toHom.map_rel' (by decide))
    · simpa only [haR] using hnA2
    · simpa only [hbR] using hnB1
  apply CleanDodecagonChain.cycle32_of_clean_chain C a b ha0 ha1 hb0' hb1'
  · intro i j hij
    exact haOnly i ⟨j,hij.symm⟩
  · intro i j hij
    apply hbOnly i
    rw [hrR]
    exact ⟨j,hij.symm⟩
  · intro i j hij
    apply Set.disjoint_left.mp hd (show a i∈Set.range a from ⟨i,rfl⟩)
    exact ⟨j,hij.symm⟩

theorem matching_two_steps {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1) :
    mate hm (C 2)=C 3 := by
  have hn : ¬mate hm (C 1)=C 2 := by
    intro h
    exact (mate_forward_iff hm hvt hmin C 0).mp h hM
  exact (mate_forward_iff hm hvt hmin C 1).mpr hn

/-- The C32 endgame needs only a canonical matching and a transported triple. -/
theorem cycle32_of_hasMate_triple_no_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5) : cycleGraph 32 ⊑ G := by
  classical
  have hEvery := triple_everywhere hvt htriple
  by_cases huni : ∃ v x, G.Adj v x ∧ x≠mate hm v ∧ UniqueEdge G v x
  · obtain ⟨v,x,hvx,hxM,huni⟩ := huni
    obtain ⟨D,hDv,hDx⟩ := edge_covered hm hdeg hmin hEvery hvx hxM
    obtain ⟨C,h0,h1,h2,hR⟩ := ThetaTwoCoverage.align_two_path hmin D
      (mate_adj hm v).symm hvx hxM.symm (mate_mem hm D hDv) hDv hDx
    have hM0 : mate hm (C 0)=C 1 := by rw [h0,h1,mate_involution hm hvt]
    have hM2 := matching_two_steps hm hvt hmin C hM0
    have huniC : UniqueEdge G (C 1) (C 2) := by simpa only [h1,h2] using huni
    obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := opposite_aligned hm hdeg hvt hmin hno5 C hM0
      (hEvery (C 0)) (Or.inl (Or.inr huniC))
    let r := DodecagonTheta.reparam C 2 false
    have hMr : mate hm (r 0)=r 1 := hM2
    have huniR : UniqueEdge G (r 0) (r 11) := uniqueEdge_symm huniC
    obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := opposite_aligned hm hdeg hvt hmin hno5 r hMr
      (hEvery (r 0)) (Or.inl (Or.inl huniR))
    exact cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
      C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4
  · have hnone : ∀ v x, G.Adj v x → x≠mate hm v → ¬UniqueEdge G v x := by
      intro v x hx hxM hU
      exact huni ⟨v,x,hx,hxM,hU⟩
    obtain ⟨v,D,_,_,_,_,_,_,_,_⟩ := htriple
    obtain ⟨C,hM0⟩ : ∃ C : (cycleGraph 12).Copy G, mate hm (C 0)=C 1 := by
      rcases mate_on_cycle hm hmin D 0 with h | h
      · exact ⟨D,h⟩
      · refine ⟨DodecagonTheta.reparam D 11 false,?_⟩
        change mate hm (D 11)=D 0
        change mate hm (D 0)=D 11 at h
        rw [←h,mate_involution hm hvt]
    have hM2 := matching_two_steps hm hvt hmin C hM0
    obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := opposite_aligned hm hdeg hvt hmin hno5 C hM0
      (hEvery (C 0)) (Or.inr hnone)
    let r := DodecagonTheta.reparam C 2 false
    have hMr : mate hm (r 0)=r 1 := hM2
    obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := opposite_aligned hm hdeg hvt hmin hno5 r hMr
      (hEvery (r 0)) (Or.inr hnone)
    exact cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
      C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4

/-- The uncovered-turn part of the clean theta3 case reduces to theta5 or C32. -/
theorem theta_three_missing_forces_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h5 : DodecagonTheta.CleanTheta G 5
  · exact Or.inl h5
  · exact Or.inr (cycle32_of_hasMate_triple_no_five G
      (hasMate_of_clean_theta_three_missing G hdeg hvt htheta hbad)
      hdeg hvt hmin hbip htriple h5)

private theorem cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

theorem theta_three_missing_forces_five_or_cycle32_forbidden {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v, TripleAt G v) (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G :=
  theta_three_missing_forces_five_or_cycle32 G hdeg hvt
    (cycle_length_ge_twelve hbip h4 h6 h8 h10) hbip htriple htheta hbad

/-- A natural covering reduction for theta3: only full turn coverage and the
theta5 alternative remain when no C32 is available. -/
theorem theta_three_triple_forces_full_turns_or_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v, TripleAt G v) (htheta : DodecagonTheta.CleanTheta G 3) :
    (∀ v, ThetaTwoCoverage.TurnSupport G v) ∨
      DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases hfull : ∀ v, ThetaTwoCoverage.TurnSupport G v
  · exact Or.inl hfull
  · exact Or.inr (theta_three_missing_forces_five_or_cycle32_forbidden G hdeg hvt
      hbip h4 h6 h8 h10 htriple htheta (not_forall.mp hfull))

#print axioms cycle32_of_hasMate_triple_no_five
#print axioms theta_three_missing_forces_five_or_cycle32
#print axioms theta_three_missing_forces_five_or_cycle32_forbidden
#print axioms theta_three_triple_forces_full_turns_or_five_or_cycle32
end ThetaThreeUncovered
