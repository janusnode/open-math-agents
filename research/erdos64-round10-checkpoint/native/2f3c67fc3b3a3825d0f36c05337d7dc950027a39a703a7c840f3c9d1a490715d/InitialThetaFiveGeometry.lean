import ThetaFiveMissingMatching
import DistinctSupportIncidence

/-! Initial theta5 geometry under the ORIGINAL three-support premise.
Reuses the checked Janus R6 intersection, reparametrization and matching theory.
No theta3 exclusion or H3 five-prefix hypothesis is assumed. -/
namespace InitialThetaFiveGeometry
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open Fin.NatCast

def OriginalTriple {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
    v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
    Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C

def MissingCoverage {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w

theorem clean_mem_swap {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G)
    (hm : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5)
    (he : ∀ i : Fin 12, i.val ≤ 5 → A i = B i) :
    ∀ i : Fin 12, B i ∈ Set.range A ↔ i.val ≤ 5 := by
  intro i
  constructor
  · rintro ⟨j,hj⟩
    have hj5 := (hm j).mp ⟨i,hj.symm⟩
    have hji : j = i := B.injective ((he j hj5).symm.trans hj)
    simpa only [hji] using hj5
  · intro hi
    exact ⟨i,he i hi⟩

/-- Reused R6 third-neighbor/no-chord argument. -/
theorem third_neighbor_not_mem {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {w : V}
    (hw : G.Adj (C 1) w) (h0 : w ≠ C 0) (h2 : w ≠ C 2) : w ∉ Set.range C := by
  rintro ⟨i,hi⟩
  have hadj : (cycleGraph 12).Adj 1 i := (ThetaSixNoFourth.copy_adj_iff hmin C 1 i).mp
    (by simpa [hi] using hw)
  have hf : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i = 0 ∨ i = 2 := by decide
  rcases hf i hadj with rfl | rfl
  · exact h0 hi.symm
  · exact h2 hi.symm

/-- Reparametrize an incident cycle with its canonical matching edge first. -/
theorem normalize_at_mate {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {x p : V} (hx : x ∈ Set.range C)
    (hp : mate hm x = p) :
    ∃ D : (cycleGraph 12).Copy G, D 0 = p ∧ D 1 = x ∧ Set.range D = Set.range C := by
  obtain ⟨i,hi⟩ := hx
  rcases mate_on_cycle hm hmin C i with h | h
  · rw [hi,hp] at h
    refine ⟨DodecagonTheta.reparam C (i+1) true,?_,?_,DodecagonTheta.range_reparam _ _ _⟩
    · change C (DodecagonTheta.reindex (i+1) true 0) = p
      simpa [DodecagonTheta.reindex] using h.symm
    · change C (DodecagonTheta.reindex (i+1) true 1) = x
      have hf : ∀ i : Fin 12, DodecagonTheta.reindex (i+1) true 1 = i := by decide
      rw [hf,hi]
  · rw [hi,hp] at h
    refine ⟨DodecagonTheta.reparam C (i+11) false,?_,?_,DodecagonTheta.range_reparam _ _ _⟩
    · change C (DodecagonTheta.reindex (i+11) false 0) = p
      simpa [DodecagonTheta.reindex] using h.symm
    · change C (DodecagonTheta.reindex (i+11) false 1) = x
      have hf : ∀ i : Fin 12, DodecagonTheta.reindex (i+11) false 1 = i := by decide
      rw [hf,hi]

structure OrientedThird {V : Type*} (G : SimpleGraph V) where
  A : (cycleGraph 12).Copy G
  B : (cycleGraph 12).Copy G
  D : (cycleGraph 12).Copy G
  clean_mem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5
  clean_eq : ∀ i : Fin 12, i.val ≤ 5 → A i = B i
  d0 : D 0 = A 1
  d1 : D 1 = A 0
  d2 : D 2 = A 11
  newA : Set.range D ≠ Set.range A
  newB : Set.range D ≠ Set.range B

theorem select_oriented_third {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) : Nonempty (OrientedThird G) := by
  classical
  have hm := ThetaFiveMissingMatching.hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta
  obtain ⟨A,B,hmem,heq⟩ := htheta
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have hh := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    intro h
    have hh := (clean_mem_swap A B hmem heq 11).mp h
    omega
  have hM : mate hm (A 0) = A 1 := by
    rcases mate_on_cycle hm hmin A 0 with h | h
    · exact h
    · have hx := mate_mem hm B (show A 0 ∈ Set.range B from ⟨0,(heq 0 (by decide)).symm⟩)
      rw [h] at hx
      exact False.elim (hA11B hx)
  obtain ⟨S⟩ := DistinctSupportIncidence.triple_everywhere hvt htriple (A 0)
  obtain ⟨C,hC,hnew⟩ := S.exists_new ![A,B] (by decide : 2 < 3)
  obtain ⟨D,hD0,hD1,hDR⟩ := normalize_at_mate hm hmin C hC hM
  have hDA : Set.range D ≠ Set.range A := by
    rw [hDR]
    exact hnew 0
  have hDB : Set.range D ≠ Set.range B := by
    rw [hDR]
    exact hnew 1
  have hN : G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12) ≠ 11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hD2 : G.Adj (A 0) (D 2) := by
    rw [←hD1]; exact D.toHom.map_rel' (by decide)
  have hport := (G.mem_neighborFinset _ _).mpr hD2
  rw [hN] at hport
  simp only [Finset.mem_insert,Finset.mem_singleton] at hport
  rcases hport with h | h | h
  · have hh : D 2 = D 0 := h.trans hD0.symm
    exact False.elim ((by decide : (2 : Fin 12) ≠ 0) (D.injective hh))
  · exact ⟨⟨A,B,D,hmem,heq,hD0,hD1,h,hDA,hDB⟩⟩
  · refine ⟨⟨B,A,D,clean_mem_swap A B hmem heq,?_,?_,?_,h,hDB,hDA⟩⟩
    · exact fun i hi => (heq i hi).symm
    · exact hD0.trans (heq 1 (by decide))
    · exact hD1.trans (heq 0 (by decide))

private theorem prefix_cases : ∀ s : Fin 12, ∀ a b : Fin 7,
    (a.val = 1 ∨ a.val = 3 ∨ a.val = 5) →
    (b.val = 1 ∨ b.val = 3 ∨ b.val = 5) →
    (11-s).val ≤ a.val →
    (∀ k : Fin 6, ((⟨k.val,by omega⟩ : Fin 12)-s).val ≤ a.val ↔ k.val ≤ b.val) →
    (b.val = 1 ∧ a.val = 3 ∧ s = 10) ∨
    (b.val = 1 ∧ a.val = 5 ∧ s = 8) ∨
    (b.val = 3 ∧ a.val = 5 ∧ s = 10) := by decide

def PrefixPattern {V : Type*} {G : SimpleGraph V} (T : OrientedThird G) (i j : ℕ) : Prop :=
  (∀ k : Fin 12, T.B k ∈ Set.range T.D ↔ k.val ≤ i) ∧
  (∀ k : Fin 12, T.A k ∈ Set.range T.D ↔ k.val ≤ i ∨ 12-j ≤ k.val)

theorem three_prefix_patterns {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v ≤ 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (T : OrientedThird G) :
    PrefixPattern T 1 2 ∨ PrefixPattern T 1 4 ∨ PrefixPattern T 3 2 := by
  have hB11D : T.B 11 ∉ Set.range T.D := by
    apply third_neighbor_not_mem hmin T.D
    · rw [T.d1,T.clean_eq 0 (by decide)]
      exact T.B.toHom.map_rel' (by decide)
    · intro h
      have hh : T.B 11 = T.B 1 := h.trans (T.d0.trans (T.clean_eq 1 (by decide)))
      exact (by decide : (11 : Fin 12) ≠ 1) (T.B.injective hh)
    · intro h
      have hh : T.A 11 ∈ Set.range T.B := ⟨11,h.trans T.d2⟩
      have := (T.clean_mem 11).mp hh
      omega
  obtain ⟨sB,b,hb,hpatB⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin
    T.B T.D T.newB.symm ⟨0,⟨1,T.d1.trans (T.clean_eq 0 (by decide))⟩⟩
  have hB0 := (hpatB 0).mp ⟨1,T.d1.trans (T.clean_eq 0 (by decide))⟩
  have hzero : sB = 0 := by
    have hf : ∀ s : Fin 12, ∀ l : Fin 7,
        (0-s).val ≤ l.val → ¬(11-s).val ≤ l.val → s = 0 := by decide
    exact hf sB b hB0 (fun h => hB11D ((hpatB 11).mpr h))
  have hmemB : ∀ k : Fin 12, T.B k ∈ Set.range T.D ↔ k.val ≤ b.val := by
    intro k
    simpa only [hzero,sub_zero] using hpatB k
  have hoddB := ThetaThreeGeometry.aligned_overlap_odd hm hvt hmin T.B T.D b hb hmemB
  obtain ⟨s,a,ha,hpatA⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin
    T.A T.D T.newA.symm ⟨0,⟨1,T.d1⟩⟩
  obtain ⟨X,Y,_,_,hmemXY,_⟩ := DodecagonTheta.align_interval hmin T.A T.D s a ha hpatA
  have hoddA := ThetaThreeGeometry.aligned_overlap_odd hm hvt hmin X Y a ha hmemXY
  have h11 := (hpatA 11).mp ⟨2,T.d2⟩
  have hprefix : ∀ k : Fin 6,
      ((⟨k.val,by omega⟩ : Fin 12)-s).val ≤ a.val ↔ k.val ≤ b.val := by
    intro k
    let t : Fin 12 := ⟨k.val,by omega⟩
    have ht : t.val ≤ 5 := by dsimp [t]; omega
    calc
      _ ↔ T.A t ∈ Set.range T.D := (hpatA t).symm
      _ ↔ T.B t ∈ Set.range T.D := by rw [T.clean_eq t ht]
      _ ↔ _ := hmemB t
  rcases prefix_cases s a b hoddA hoddB h11 hprefix with h | h | h
  · refine Or.inl ⟨?_,?_⟩
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-10).val ≤ 3 ↔ k.val ≤ 1 ∨ 12-2 ≤ k.val) k
  · refine Or.inr (Or.inl ⟨?_,?_⟩)
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-8).val ≤ 5 ↔ k.val ≤ 1 ∨ 12-4 ≤ k.val) k
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-10).val ≤ 5 ↔ k.val ≤ 3 ∨ 12-2 ≤ k.val) k

theorem initial_three_patterns {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    ∃ T : OrientedThird G, PrefixPattern T 1 2 ∨ PrefixPattern T 1 4 ∨ PrefixPattern T 3 2 := by
  obtain ⟨T⟩ := select_oriented_third G hdeg hvt hmin hmissing htheta htriple
  refine ⟨T,?_⟩
  exact three_prefix_patterns
    (ThetaFiveMissingMatching.hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta)
    (fun v => (hdeg v).le) hvt hmin T

#print axioms select_oriented_third
#print axioms three_prefix_patterns
#print axioms initial_three_patterns
end InitialThetaFiveGeometry
