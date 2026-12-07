import ThetaTwoCoverage

/-! Four distinct C12 supports at every vertex follow from theta2 coverage. -/
namespace ThetaTwoCoverage
open SimpleGraph Function
open Fin.NatCast

private theorem third_neighbor_not_mem {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {w : V}
    (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) : w∉Set.range C := by
  rintro ⟨i,hi⟩
  have hadj : (cycleGraph 12).Adj 1 i := (ThetaSixNoFourth.copy_adj_iff hmin C 1 i).mp
    (by simpa [hi] using hw)
  have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
  rcases hfinite i hadj with rfl | rfl
  · exact h0 hi.symm
  · exact h2 hi.symm

private theorem support_ne_map {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
    Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
  intro he
  apply hne
  ext x
  constructor
  · rintro ⟨i,hi⟩
    have hgx : g x∈Set.range (g.toCopy.comp C) := ⟨i,congrArg g hi⟩
    rw [he] at hgx
    obtain ⟨j,hj⟩ := hgx
    exact ⟨j,g.injective hj⟩
  · rintro ⟨i,hi⟩
    have hgx : g x∈Set.range (g.toCopy.comp D) := ⟨i,congrArg g hi⟩
    rw [← he] at hgx
    obtain ⟨j,hj⟩ := hgx
    exact ⟨j,g.injective hj⟩

/-- There are at least four distinct C12 vertex supports through every vertex. -/
theorem four_supports_of_clean_theta_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D := by
  classical
  have hcover := all_two_paths_of_clean_theta_two G hdeg hvt hmin htheta
  obtain ⟨A,B,hmem,heq⟩ := htheta
  have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
  have hex : ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
    by_contra hn
    have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
      intro w hw
      have hw' : w=A 0 ∨ w=A 2 := by
        by_contra h
        have hh := not_or.mp h
        exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
    have hle := Finset.card_le_card hsub
    have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
    have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
    omega
  obtain ⟨w,hw,hw0,hw2⟩ := hex
  have hwA : w∉Set.range A := third_neighbor_not_mem hmin A hw hw0 hw2
  have hwB : w∉Set.range B := third_neighbor_not_mem hmin B
    (by rw [← heq 1 (by decide)]; exact hw)
    (by rw [← heq 0 (by decide)]; exact hw0)
    (by rw [← heq 2 (by decide)]; exact hw2)
  obtain ⟨C,hC0,hC1,hC2⟩ := hcover (A 0) (A 1) w (A.toHom.map_rel' (by decide)) hw hw0.symm
  obtain ⟨D,hD0,hD1,hD2⟩ := hcover (A 2) (A 1) w (A.toHom.map_rel' (by decide)) hw hw2.symm
  have h0D : A 0∉Set.range D := third_neighbor_not_mem hmin D
    (by rw [hD1]; exact A.toHom.map_rel' (by decide))
    (by rw [hD0]; exact h02)
    (by rw [hD2]; exact hw0.symm)
  have hAB : Set.range A≠Set.range B := by
    intro he
    have hh : A 11∈Set.range B := he ▸ (show A 11∈Set.range A from ⟨11,rfl⟩)
    have hh' := (hmem 11).mp hh
    omega
  have hAC : Set.range A≠Set.range C := by intro he; exact hwA (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
  have hAD : Set.range A≠Set.range D := by intro he; exact hwA (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
  have hBC : Set.range B≠Set.range C := by intro he; exact hwB (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
  have hBD : Set.range B≠Set.range D := by intro he; exact hwB (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
  have hCD : Set.range C≠Set.range D := by
    intro he
    exact h0D (he ▸ (show A 0∈Set.range C from ⟨0,hC0⟩))
  intro v
  obtain ⟨g,hg⟩ := hvt (A 1) v
  refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,g.toCopy.comp D,
    ⟨1,hg⟩,⟨1,?_⟩,⟨1,?_⟩,⟨1,?_⟩,
    support_ne_map g A B hAB,support_ne_map g A C hAC,support_ne_map g A D hAD,
    support_ne_map g B C hBC,support_ne_map g B D hBD,support_ne_map g C D hCD⟩
  · change g (B 1)=v
    rw [← heq 1 (by decide),hg]
  · change g (C 1)=v
    rw [hC1,hg]
  · change g (D 1)=v
    rw [hD1,hg]

#print axioms four_supports_of_clean_theta_two
end ThetaTwoCoverage
