import ThetaThreeUncovered

/-! A triple of shortest-cycle supports supplies the branch needed by the
canonical-matching proof; no specified clean theta length is required. -/
namespace ThetaTripleMissing
open SimpleGraph Function ThetaThreeMatching ThetaThreeSelection
open Fin.NatCast

theorem hasMate_of_branch_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (A B : (cycleGraph 12).Copy G) (h0 : A 0=B 0) (h1 : A 1=B 1)
    (hA11B : A 11∉Set.range B) (hB11A : B 11∉Set.range A)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  classical
  obtain ⟨z,hz⟩ := hbad
  have hbad0 : ¬ThetaTwoCoverage.TurnSupport G (A 0) := by
    intro h
    obtain ⟨g,hg⟩ := hvt (A 0) z
    exact hz (by simpa only [hg] using ThetaTwoCoverage.turnSupport_map g h)
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [h0]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [h1]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hp : Universal G (A 0) (A 1) := by
    refine ⟨A.toHom.map_rel' (by decide),?_⟩
    exact ThetaTwoCoverage.common_neighbor_of_missing_turn hN
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,h0.symm⟩,⟨1,h1.symm⟩,⟨11,rfl⟩⟩ hbad0
  have huniq : ∀ w, Universal G (A 0) w → w=A 1 := by
    intro w hw
    have hwA := hw.2 A ⟨0,rfl⟩
    have hwB := hw.2 B ⟨0,h0.symm⟩
    have hwN := (G.mem_neighborFinset _ _).mpr hw.1
    rw [hN] at hwN
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
    rcases hwN with h | h | h
    · exact h
    · exact False.elim (hA11B (h ▸ hwB))
    · exact False.elim (hB11A (h ▸ hwA))
  intro v
  obtain ⟨g,hg⟩ := hvt (A 0) v
  refine ⟨g (A 1),by simpa only [hg] using universal_map g hp,?_⟩
  intro w hw
  have hw' : Universal G (A 0) (g.symm w) := by
    have hh := universal_map g.symm hw
    simpa only [←hg,g.symm_apply_apply] using hh
  have he := congrArg g (huniq _ hw')
  simpa using he

theorem hasMate_of_triple_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htriple : ∃ v, TripleAt G v)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  obtain ⟨v,C,D,_,hCv,hDv,_,hCD,_,_⟩ := htriple
  have hmeet : ∃ i, C i∈Set.range D := by
    obtain ⟨i,hi⟩ := hCv
    exact ⟨i,by rw [hi]; exact hDv⟩
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval
    (fun v => (hdeg v).le) hmin C D hCD hmeet
  obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
  have hA11B : A 11∉Set.range B := by
    intro h
    have := (hmem 11).mp h
    have := l.isLt
    omega
  have hB11A : B 11∉Set.range A := by
    rintro ⟨i,hi⟩
    have hil := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i=11 := B.injective ((heq i hil).symm.trans hi)
    subst i
    have := l.isLt
    omega
  exact hasMate_of_branch_missing G hdeg hvt A B
    (heq 0 (by omega)) (heq 1 (by simpa using hl)) hA11B hB11A hbad

theorem triple_missing_turn_forces_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h5 : DodecagonTheta.CleanTheta G 5
  · exact Or.inl h5
  · exact Or.inr (ThetaThreeUncovered.cycle32_of_hasMate_triple_no_five G
      (hasMate_of_triple_missing G hdeg hvt hmin htriple hbad)
      hdeg hvt hmin hbip htriple h5)

theorem cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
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

/-- Missing ordered C12 two-path coverage forces theta5 or C32 in the triple
case, with no clean-theta premise. -/
theorem triple_missing_data {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) :
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  classical
  have girth := cycle_length_ge_twelve hbip h4 h6 h8 h10
  have bad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v := by
    by_contra hn
    have full : ∀ v, ThetaTwoCoverage.TurnSupport G v := by
      intro v
      by_contra hv
      exact hn ⟨v,hv⟩
    apply hmissing
    intro u v w huv hvw huw
    obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
    obtain ⟨D,h0,h1,h2,_⟩ := ThetaTwoCoverage.align_two_path girth C huv hvw huw hu hv hw
    exact ⟨D,h0,h1,h2⟩
  exact triple_missing_turn_forces_five_or_cycle32 G hdeg hvt girth hbip htriple bad

#print axioms hasMate_of_triple_missing
#print axioms triple_missing_data
end ThetaTripleMissing
