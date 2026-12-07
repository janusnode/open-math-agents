import ThetaSixNoFourth

/-! Finite incidence gives C12 two-path coverage from a clean theta2. -/
namespace ThetaTwoCoverage
open SimpleGraph Function
open Fin.NatCast

def TurnSupport {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

private theorem range_comp_iso {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
    g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

theorem turnSupport_map {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) {v : V} (h : TurnSupport G v) : TurnSupport G (g v) := by
  intro x y hx hy hxy
  have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
  have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
  obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
    (fun he => hxy (g.symm.injective he))
  refine ⟨g.toCopy.comp C,(range_comp_iso g C v).mpr hv,?_,?_⟩
  · simpa using (range_comp_iso g C (g.symm x)).mpr hu
  · simpa using (range_comp_iso g C (g.symm y)).mpr hw

/-- Align a shortest-cycle support along an actual ordered two-edge path. -/
theorem align_two_path {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {x v y : V}
    (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
    (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
      Set.range D = Set.range C := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by simpa [hi,hj] using hxv.symm)
  have hik : (cycleGraph 12).Adj i k := (ThetaSixNoFourth.copy_adj_iff hmin C i k).mp
    (by simpa [hi,hk] using hvy)
  have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
  have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
      (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
      DodecagonTheta.reindex j flip 0=j ∧ DodecagonTheta.reindex j flip 1=i ∧
      DodecagonTheta.reindex j flip 2=k := by decide
  obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
  refine ⟨DodecagonTheta.reparam C j flip,?_,?_,?_,DodecagonTheta.range_reparam C j flip⟩
  · change C (DodecagonTheta.reindex j flip 0)=x; rw [h0,hj]
  · change C (DodecagonTheta.reindex j flip 1)=v; rw [h1,hi]
  · change C (DodecagonTheta.reindex j flip 2)=y; rw [h2,hk]

noncomputable def copiesAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : Finset ((cycleGraph 12).Copy G) := by
  classical
  exact Finset.univ.filter (fun C => v ∈ Set.range C)

theorem mem_copiesAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (C : (cycleGraph 12).Copy G) : C∈copiesAt G v ↔ v∈Set.range C := by
  classical
  simp [copiesAt]

private def copyEquiv {V : Type*} {G : SimpleGraph V} (g : G ≃g G) :
    (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G where
  toFun C := g.toCopy.comp C
  invFun C := g.symm.toCopy.comp C
  left_inv C := by ext i; exact g.symm_apply_apply (C i)
  right_inv C := by ext i; exact g.apply_symm_apply (C i)

/-- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
theorem copiesAt_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
    (copiesAt G v).card = (copiesAt G w).card := by
  classical
  obtain ⟨g,hg⟩ := hvt v w
  have heq : (copiesAt G v).map (copyEquiv g).toEmbedding = copiesAt G w := by
    ext C
    simp only [Finset.mem_map_equiv, mem_copiesAt]
    change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
    rw [← hg]
    simpa using (range_comp_iso g.symm C (g v))
  rw [← heq,Finset.card_map]

/-- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
theorem incidence_reverse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
    ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
  classical
  have hsub : copiesAt G v ⊆ copiesAt G w := by
    intro C hC
    exact (mem_copiesAt G w C).mpr (h C ((mem_copiesAt G v C).mp hC))
  have heq := Finset.eq_of_subset_of_card_le hsub (copiesAt_card_eq hvt v w).ge
  intro C hC
  exact (mem_copiesAt G v C).mp (heq ▸ (mem_copiesAt G w C).mpr hC)

theorem neighborFinset_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    G.neighborFinset v = {p,q,r} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hp
    · exact (G.mem_neighborFinset _ _).mpr hq
    · exact (G.mem_neighborFinset _ _).mpr hr
  · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
    rw [hc]
    exact (hdeg v).le

private theorem turnSupport_of_three_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
    (hN : G.neighborFinset v={p,q,r})
    (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
    (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
    (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
    TurnSupport G v := by
  classical
  intro x y hx hy hxy
  have hx' : x=p ∨ x=q ∨ x=r := by
    have hh := (G.mem_neighborFinset v x).mpr hx
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hy' : y=p ∨ y=q ∨ y=r := by
    have hh := (G.mem_neighborFinset v y).mpr hy
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact hpq
  · exact hpr
  · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
  · exact False.elim (hxy rfl)
  · exact hqr
  · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
  · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
  · exact False.elim (hxy rfl)

theorem common_neighbor_of_missing_turn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
    (hN : G.neighborFinset v={p,q,r})
    (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
    (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
    (hn : ¬ TurnSupport G v) :
    ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
  classical
  intro C hCv
  by_contra hp
  obtain ⟨i,hi⟩ := hCv
  have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
    have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
  have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
  have hnext := hneighbor (i+1) (hstep i)
  have hprev := hneighbor (i+11) (hback i)
  have hne : C (i+1)≠C (i+11) := by
    intro he
    have h : ∀ i : Fin 12, i+1≠i+11 := by decide
    exact h i (C.injective he)
  have hqr : q∈Set.range C ∧ r∈Set.range C := by
    rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
    all_goals first
      | exact False.elim (hp ⟨i+1,hnp⟩)
      | exact False.elim (hp ⟨i+11,hpp⟩)
      | exact False.elim (hne (hnq.trans hpq.symm))
      | exact False.elim (hne (hnr.trans hpr.symm))
      | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
      | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
  exact hn (turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)

/-- A clean theta2 gives all neighbor-pair types everywhere. -/
theorem turnSupport_of_clean_theta_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∀ v, TurnSupport G v := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  intro z
  by_contra hz
  have hbad (v : V) : ¬ TurnSupport G v := by
    intro hv
    obtain ⟨g,hg⟩ := hvt v z
    exact hz (by simpa only [hg] using turnSupport_map g hv)
  have hN0 : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · intro h
      have hi := (hmem 11).mp ⟨11,h.symm⟩
      omega
  have hN2 : G.neighborFinset (A 2)={A 1,A 3,B 3} := by
    apply neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 2 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠3) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠3) (B.injective h)
    · intro h
      have hi := (hmem 3).mp ⟨3,h.symm⟩
      omega
  have hf0 : ∀ C : (cycleGraph 12).Copy G,
      A 0∈Set.range C → A 1∈Set.range C :=
    common_neighbor_of_missing_turn hN0
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩
      (hbad (A 0))
  have hf2 : ∀ C : (cycleGraph 12).Copy G,
      A 2∈Set.range C → A 1∈Set.range C :=
    common_neighbor_of_missing_turn hN2
      ⟨A,⟨2,rfl⟩,⟨1,rfl⟩,⟨3,rfl⟩⟩
      ⟨B,⟨2,(heq 2 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨3,rfl⟩⟩
      (hbad (A 2))
  have hr0 := incidence_reverse hvt hf0
  have hr2 := incidence_reverse hvt hf2
  have hcommon (y : V) (hy : G.Adj (A 0) y)
      (hAy : y∈Set.range A) (hBy : y∈Set.range B) : y=A 1 := by
    obtain ⟨i,hi⟩ := hAy
    have hi2 : i.val≤2 := (hmem i).mp (by rw [hi]; exact hBy)
    have hadj : (cycleGraph 12).Adj 0 i := (ThetaSixNoFourth.copy_adj_iff hmin A 0 i).mp
      (by simpa [hi] using hy)
    have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 0 i → i.val≤2 → i=1 := by decide
    exact hi.symm.trans (congrArg A (hfinite i hadj hi2))
  obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
  have hpre (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) :
      A 1∈Set.range (g.symm.toCopy.comp C) := by
    have hh := (range_comp_iso g.symm C (A 0)).mpr hC
    simpa only [← hg,g.symm_apply_apply] using hh
  have htransport (x : V)
      (hx : ∀ C : (cycleGraph 12).Copy G, A 1∈Set.range C → x∈Set.range C)
      (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) : g x∈Set.range C := by
    obtain ⟨i,hi⟩ := hx (g.symm.toCopy.comp C) (hpre C hC)
    exact ⟨i,by simpa using congrArg g hi⟩
  have hG0 : G.Adj (A 0) (g (A 0)) := by
    have hh : G.Adj (g (A 1)) (g (A 0)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 0))
    simpa only [hg] using hh
  have hG2 : G.Adj (A 0) (g (A 2)) := by
    have hh : G.Adj (g (A 1)) (g (A 2)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 2))
    simpa only [hg] using hh
  have hzero : g (A 0)=A 1 := hcommon _ hG0
    (htransport _ hr0 A ⟨0,rfl⟩)
    (htransport _ hr0 B ⟨0,(heq 0 (by decide)).symm⟩)
  have htwo : g (A 2)=A 1 := hcommon _ hG2
    (htransport _ hr2 A ⟨0,rfl⟩)
    (htransport _ hr2 B ⟨0,(heq 0 (by decide)).symm⟩)
  exact (by decide : (0 : Fin 12)≠2) (A.injective (g.injective (hzero.trans htwo.symm)))

/-- Every ordered nonbacktracking two-edge path lies on a C12. -/
theorem all_two_paths_of_clean_theta_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y := by
  intro x v y hxv hvy hxy
  obtain ⟨C,hv,hx,hy⟩ := turnSupport_of_clean_theta_two G hdeg hvt hmin htheta v
    x y hxv.symm hvy hxy
  obtain ⟨D,h0,h1,h2,_⟩ := align_two_path hmin C hxv hvy hxy hx hv hy
  exact ⟨D,h0,h1,h2⟩

#print axioms turnSupport_of_clean_theta_two
#print axioms all_two_paths_of_clean_theta_two
end ThetaTwoCoverage
