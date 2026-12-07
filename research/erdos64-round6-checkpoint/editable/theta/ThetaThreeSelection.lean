import ThetaThreeGeometry

/-! Existential opposite-corner selection at matching edges.  No quotient
of cycle parametrizations or global cycle-count signature is needed. -/
namespace ThetaThreeSelection
open SimpleGraph Function ThetaThreeMatching ThetaThreeGeometry
open Fin.NatCast

def TripleAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ A B C : (cycleGraph 12).Copy G,
    v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧
    Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C

theorem support_ne_map {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
    Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
  intro he
  apply hne
  ext v
  have hC := range_comp_iso g C v
  have hD := range_comp_iso g D v
  rw [he] at hC
  exact hC.symm.trans hD

theorem triple_everywhere {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (htriple : ∃ v, TripleAt G v) :
    ∀ v, TripleAt G v := by
  obtain ⟨v,A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := htriple
  intro w
  obtain ⟨g,hg⟩ := hvt v w
  refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,?_,?_,?_,
    support_ne_map g A B hAB,support_ne_map g A C hAC,support_ne_map g B C hBC⟩
  · rw [←hg]; exact (range_comp_iso g A v).mpr hA
  · rw [←hg]; exact (range_comp_iso g B v).mpr hB
  · rw [←hg]; exact (range_comp_iso g C v).mpr hC

theorem two_distinct_other {V : Type*} {G : SimpleGraph V} {v : V}
    (htriple : TripleAt G v) (C : (cycleGraph 12).Copy G) :
    ∃ A B : (cycleGraph 12).Copy G, v∈Set.range A ∧ v∈Set.range B ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C := by
  obtain ⟨A,B,D,hA,hB,hD,hAB,hAD,hBD⟩ := htriple
  by_cases hAC : Set.range A=Set.range C
  · exact ⟨B,D,hB,hD,hBD,fun hBC => hAB (hAC.trans hBC.symm),
      fun hDC => hAD (hAC.trans hDC.symm)⟩
  · by_cases hBC : Set.range B=Set.range C
    · exact ⟨A,D,hA,hD,hAD,hAC,fun hDC => hBD (hBC.trans hDC.symm)⟩
    · exact ⟨A,B,hA,hB,hAB,hAC,hBC⟩

theorem align_edge {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) {v w : V}
    (hv : v∈Set.range C) (hw : w∈Set.range C) (hadj : G.Adj v w) :
    ∃ D : (cycleGraph 12).Copy G, D 0=v ∧ D 1=w ∧ Set.range D=Set.range C := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hw
  have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by simpa only [hi,hj] using hadj)
  have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → ∃ flip : Bool,
      DodecagonTheta.reindex i flip 0=i ∧ DodecagonTheta.reindex i flip 1=j := by decide
  obtain ⟨flip,h0,h1⟩ := hf i j hij
  refine ⟨DodecagonTheta.reparam C i flip,?_,?_,DodecagonTheta.range_reparam C i flip⟩
  · change C (DodecagonTheta.reindex i flip 0)=v
    rw [h0,hi]
  · change C (DodecagonTheta.reindex i flip 1)=w
    rw [h1,hj]

theorem neighbor_mem_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) {x : V} (hx : G.Adj (C i) x) :
    x∈Set.range C ↔ x=C (i+1) ∨ x=C (i+11) := by
  constructor
  · rintro ⟨j,hj⟩
    have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
      (by simpa only [hj] using hx)
    have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
    rcases hf i j hij with h | h
    · exact Or.inl (hj.symm.trans (congrArg C h))
    · exact Or.inr (hj.symm.trans (congrArg C h))
  · rintro (rfl | rfl)
    · exact ⟨i+1,rfl⟩
    · exact ⟨i+11,rfl⟩

theorem third_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (v x y : V) (hxy : x≠y) :
    ∃ z, G.Adj v z ∧ z≠x ∧ z≠y := by
  classical
  by_contra hn
  have hsub : G.neighborFinset v ⊆ ({x,y} : Finset V) := by
    intro z hz
    have hz' : z=x ∨ z=y := by
      by_contra h
      exact hn ⟨z,(G.mem_neighborFinset _ _).mp hz,(not_or.mp h).1,(not_or.mp h).2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hz'
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset v).card=3 := hdeg v
  have hd : ({x,y} : Finset V).card=2 := by simp [hxy]
  omega

theorem cycle_one_of_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    {v w x y : V} (hM : mate hm v=w)
    (hN : G.neighborFinset v={w,x,y}) (hwx : w≠x) (hwy : w≠y) (hxy : x≠y)
    (C : (cycleGraph 12).Copy G) (hv : v∈Set.range C) :
    (x∈Set.range C ∧ y∉Set.range C) ∨ (y∈Set.range C ∧ x∉Set.range C) := by
  classical
  have hw : w∈Set.range C := by rw [←hM]; exact mate_mem hm C hv
  obtain ⟨D,h0,h1,hR⟩ := align_edge hmin C hv hw (by rw [←hM]; exact mate_adj hm v)
  have hDx : G.Adj (D 0) x := by
    rw [h0]
    apply (G.mem_neighborFinset _ _).mp
    rw [hN]
    simp
  have hDy : G.Adj (D 0) y := by
    rw [h0]
    apply (G.mem_neighborFinset _ _).mp
    rw [hN]
    simp
  have hxiff : x∈Set.range D ↔ x=D 11 := by
    rw [neighbor_mem_iff hmin D 0 hDx]
    change (x=D 1 ∨ x=D 11) ↔ x=D 11
    exact or_iff_right (by simpa only [h1] using hwx.symm)
  have hyiff : y∈Set.range D ↔ y=D 11 := by
    rw [neighbor_mem_iff hmin D 0 hDy]
    change (y=D 1 ∨ y=D 11) ↔ y=D 11
    exact or_iff_right (by simpa only [h1] using hwy.symm)
  have h11 : D 11=x ∨ D 11=y := by
    have hh : D 11∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr
      (by rw [←h0]; exact D.toHom.map_rel' (by decide))
    rw [hN] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · exact False.elim ((by decide : (11 : Fin 12)≠1) (D.injective (hh.trans h1.symm)))
    · exact Or.inl hh
    · exact Or.inr hh
  rw [←hR]
  rcases h11 with h | h
  · exact Or.inl ⟨hxiff.mpr h.symm,fun hy => hxy (h.symm.trans (hyiff.mp hy).symm)⟩
  · exact Or.inr ⟨hyiff.mpr h.symm,fun hx => hxy ((hxiff.mp hx).trans h)⟩

def UniqueEdge {V : Type*} (G : SimpleGraph V) (v x : V) : Prop :=
  ∀ C D : (cycleGraph 12).Copy G,
    v∈Set.range C → x∈Set.range C → v∈Set.range D → x∈Set.range D →
    Set.range C=Set.range D

theorem uniqueEdge_symm {V : Type*} {G : SimpleGraph V} {v x : V}
    (h : UniqueEdge G v x) : UniqueEdge G x v := by
  intro C D hC1 hC0 hD1 hD0
  exact h C D hC0 hC1 hD0 hD1

theorem edge_covered {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htriple : ∀ v, TripleAt G v) {v x : V}
    (hx : G.Adj v x) (hxM : x≠mate hm v) :
    ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ x∈Set.range C := by
  classical
  by_contra hn
  have hnot : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → x∉Set.range C := by
    intro C hv hxC
    exact hn ⟨C,hv,hxC⟩
  obtain ⟨C,_,_,hv,_,_,_,_,_⟩ := htriple v
  have hw := mate_mem hm C hv
  obtain ⟨D,h0,h1,hR⟩ := align_edge hmin C hv hw (mate_adj hm v)
  have hyx : D 11≠x := by
    intro h
    exact hnot C hv (hR ▸ (show x∈Set.range D from ⟨11,h⟩))
  have hwy : mate hm v≠D 11 := by
    intro h
    exact (by decide : (1 : Fin 12)≠11) (D.injective (h1.trans h))
  have hN : G.neighborFinset v={mate hm v,D 11,x} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact mate_adj hm v
    · rw [←h0]; exact D.toHom.map_rel' (by decide)
    · exact hx
    · exact hwy
    · exact hxM.symm
    · exact hyx
  have hy : Universal G v (D 11) := by
    refine ⟨by rw [←h0]; exact D.toHom.map_rel' (by decide),?_⟩
    intro E hvE
    rcases cycle_one_of_two hm hmin rfl hN hwy hxM.symm hyx E hvE with h | h
    · exact h.1
    · exact False.elim (hnot E hvE h.1)
  exact hwy (mate_eq_of_universal hm hy)

theorem cell_unique_general {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    {v w x y : V} (hM : mate hm v=w)
    (hx : G.Adj v x) (hy : G.Adj w y) (hxw : x≠w) (hyv : y≠v)
    (C D : (cycleGraph 12).Copy G)
    (hCv : v∈Set.range C) (hCx : x∈Set.range C) (hCy : y∈Set.range C)
    (hDv : v∈Set.range D) (hDx : x∈Set.range D) (hDy : y∈Set.range D) :
    Set.range C=Set.range D := by
  have hCw : w∈Set.range C := by rw [←hM]; exact mate_mem hm C hCv
  have hDw : w∈Set.range D := by rw [←hM]; exact mate_mem hm D hDv
  obtain ⟨E,h0,h1,hR⟩ := align_edge hmin C hCv hCw (by rw [←hM]; exact mate_adj hm v)
  have hxE : x∈Set.range E := hR.symm ▸ hCx
  have hyE : y∈Set.range E := hR.symm ▸ hCy
  have hx11 : x=E 11 := by
    have hh := (neighbor_mem_iff hmin E 0 (by simpa only [h0] using hx)).mp hxE
    exact hh.resolve_left (by change x≠E 1; simpa only [h1] using hxw)
  have hy2 : y=E 2 := by
    have hh := (neighbor_mem_iff hmin E 1 (by simpa only [h1] using hy)).mp hyE
    exact hh.resolve_right (by change y≠E 0; simpa only [h0] using hyv)
  apply hR.symm.trans
  apply cell_unique hm hdeg hvt hmin hno5 E D
  · simpa only [h0,h1] using hM
  · simpa only [h0] using hDv
  · simpa only [h1] using hDw
  · simpa only [←hx11] using hDx
  · simpa only [←hy2] using hDy

/-- Either a unique-support connector or the global absence of such F edges
supplies the opposite corner at this matching edge. -/
theorem opposite_aligned {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1)
    (htriple : TripleAt G (C 0))
    (hselect : (UniqueEdge G (C 0) (C 11) ∨ UniqueEdge G (C 1) (C 2)) ∨
      (∀ v x, G.Adj v x → x≠mate hm v → ¬UniqueEdge G v x)) :
    ∃ E : (cycleGraph 12).Copy G,
      C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
  classical
  obtain ⟨p,hp,hp1,hp11⟩ := third_neighbor hdeg (C 0) (C 1) (C 11)
    (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h))
  obtain ⟨q,hq,hq0,hq2⟩ := third_neighbor hdeg (C 1) (C 0) (C 2)
    (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h))
  have hM1 : mate hm (C 1)=C 0 := by rw [←hM,mate_involution hm hvt]
  have hN0 : G.neighborFinset (C 0)={C 1,C 11,p} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact C.toHom.map_rel' (by decide)
    · exact C.toHom.map_rel' (by decide)
    · exact hp
    · exact fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)
    · exact hp1.symm
    · exact hp11.symm
  have hN1 : G.neighborFinset (C 1)={C 0,C 2,q} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact C.toHom.map_rel' (by decide)
    · exact C.toHom.map_rel' (by decide)
    · exact hq
    · exact fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)
    · exact hq0.symm
    · exact hq2.symm
  have choices0 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
    cycle_one_of_two hm hmin hM hN0
      (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)) hp1.symm hp11.symm E hv
  have choices1 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
    cycle_one_of_two hm hmin hM1 hN1
      (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)) hq0.symm hq2.symm E
      (by rw [←hM]; exact mate_mem hm E hv)
  have finish (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
      (hpE : p∈Set.range E) (hqE : q∈Set.range E) :
      ∃ E : (cycleGraph 12).Copy G,
        C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
    refine ⟨E,hv,by rw [←hM]; exact mate_mem hm E hv,?_,?_⟩
    · rcases choices0 E hv with h | h
      · exact False.elim (h.2 hpE)
      · exact h.2
    · rcases choices1 E hv with h | h
      · exact False.elim (h.2 hqE)
      · exact h.2
  by_contra hn
  have hnotpq (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
      (hpE : p∈Set.range E) : q∉Set.range E := by
    intro hqE
    exact hn (finish E hv hpE hqE)
  rcases hselect with huni | hnone
  · obtain ⟨A,B,hAv,hBv,hAB,hAC,hBC⟩ := two_distinct_other htriple C
    have hAw : C 1∈Set.range A := by rw [←hM]; exact mate_mem hm A hAv
    have hBw : C 1∈Set.range B := by rw [←hM]; exact mate_mem hm B hBv
    rcases huni with huni | huni
    · have hA11 : C 11∉Set.range A := fun h => hAC (huni A C hAv h ⟨0,rfl⟩ ⟨11,rfl⟩)
      have hB11 : C 11∉Set.range B := fun h => hBC (huni B C hBv h ⟨0,rfl⟩ ⟨11,rfl⟩)
      have hAp : p∈Set.range A := by
        rcases choices0 A hAv with h | h
        · exact False.elim (hA11 h.1)
        · exact h.1
      have hBp : p∈Set.range B := by
        rcases choices0 B hBv with h | h
        · exact False.elim (hB11 h.1)
        · exact h.1
      have hA2 : C 2∈Set.range A := by
        rcases choices1 A hAv with h | h
        · exact h.1
        · exact False.elim (hnotpq A hAv hAp h.1)
      have hB2 : C 2∈Set.range B := by
        rcases choices1 B hBv with h | h
        · exact h.1
        · exact False.elim (hnotpq B hBv hBp h.1)
      exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
        (C.toHom.map_rel' (by decide)) hp1
        (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)
    · have hA2 : C 2∉Set.range A := fun h => hAC (huni A C hAw h ⟨1,rfl⟩ ⟨2,rfl⟩)
      have hB2 : C 2∉Set.range B := fun h => hBC (huni B C hBw h ⟨1,rfl⟩ ⟨2,rfl⟩)
      have hAq : q∈Set.range A := by
        rcases choices1 A hAv with h | h
        · exact False.elim (hA2 h.1)
        · exact h.1
      have hBq : q∈Set.range B := by
        rcases choices1 B hBv with h | h
        · exact False.elim (hB2 h.1)
        · exact h.1
      have hA11 : C 11∈Set.range A := by
        rcases choices0 A hAv with h | h
        · exact h.1
        · exact False.elim (hnotpq A hAv h.1 hAq)
      have hB11 : C 11∈Set.range B := by
        rcases choices0 B hBv with h | h
        · exact h.1
        · exact False.elim (hnotpq B hBv h.1 hBq)
      exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM
        (C.toHom.map_rel' (by decide)) hq
        (fun h => (by decide : (11 : Fin 12)≠1) (C.injective h)) hq0
        A B hAv hA11 hAq hBv hB11 hBq)
  · have hnp : ¬UniqueEdge G (C 0) p := hnone _ _ hp (by simpa only [hM] using hp1)
    simp only [UniqueEdge,not_forall] at hnp
    obtain ⟨A,B,hAv,hAp,hBv,hBp,hAB⟩ := hnp
    have hA2 : C 2∈Set.range A := by
      rcases choices1 A hAv with h | h
      · exact h.1
      · exact False.elim (hnotpq A hAv hAp h.1)
    have hB2 : C 2∈Set.range B := by
      rcases choices1 B hBv with h | h
      · exact h.1
      · exact False.elim (hnotpq B hBv hBp h.1)
    exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
      (C.toHom.map_rel' (by decide)) hp1
      (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)

theorem align_side {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C E : (cycleGraph 12).Copy G)
    (h0 : C 0∈Set.range E) (h1 : C 1∈Set.range E)
    (hn11 : C 11∉Set.range E) (hn2 : C 2∉Set.range E) :
    ∃ a : (cycleGraph 12).Copy G, a 0=C 0 ∧ a 1=C 1 ∧ Set.range a=Set.range E ∧
      (∀ i : Fin 12, a i∈Set.range C → i=0 ∨ i=1) := by
  obtain ⟨a,ha0,ha1,haR⟩ := align_edge hmin E h0 h1 (C.toHom.map_rel' (by decide))
  have hpat := edge_intersection_of_divergence hdeg hmin C E h0 h1 hn11 hn2
  refine ⟨a,ha0,ha1,haR,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hi
  have hjE : C j∈Set.range E := by rw [hj,←haR]; exact ⟨i,rfl⟩
  rcases (hpat j).mp hjE with hj0 | hj1
  · exact Or.inl (a.injective (hj.symm.trans (by subst j; exact ha0.symm)))
  · exact Or.inr (a.injective (hj.symm.trans (by subst j; exact ha1.symm)))

#print axioms edge_covered
#print axioms cell_unique_general
#print axioms opposite_aligned
end ThetaThreeSelection
