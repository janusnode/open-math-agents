import ThetaTwoCoverage

/-! A missing shortest-cycle turn yields a canonical matching when a clean
theta3 supplies two distinct turn types at every vertex. -/
namespace ThetaThreeMatching
open SimpleGraph Function
open Fin.NatCast

def Universal {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  G.Adj v w ∧ ∀ C : (cycleGraph 12).Copy G, v ∈ Set.range C → w ∈ Set.range C

def HasMate {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃! w, Universal G v w

theorem range_comp_iso {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
    g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

theorem universal_map {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) {v w : V} (h : Universal G v w) :
    Universal G (g v) (g w) := by
  refine ⟨g.toHom.map_rel' h.1, ?_⟩
  intro C hC
  have hv : v ∈ Set.range (g.symm.toCopy.comp C) := by
    simpa using (range_comp_iso g.symm C (g v)).mpr hC
  obtain ⟨i,hi⟩ := h.2 _ hv
  exact ⟨i,by simpa using congrArg g hi⟩

theorem hasMate_of_clean_theta_three_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  obtain ⟨z,hz⟩ := hbad
  have hbad0 : ¬ ThetaTwoCoverage.TurnSupport G (A 0) := by
    intro h
    obtain ⟨g,hg⟩ := hvt (A 0) z
    exact hz (by simpa only [hg] using ThetaTwoCoverage.turnSupport_map g h)
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    rintro ⟨i,hi⟩
    have hi3 := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i=11 := B.injective ((heq i hi3).symm.trans hi)
    subst i
    omega
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hp : Universal G (A 0) (A 1) := by
    refine ⟨A.toHom.map_rel' (by decide), ?_⟩
    exact ThetaTwoCoverage.common_neighbor_of_missing_turn hN
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩ hbad0
  have huniq : ∀ w, Universal G (A 0) w → w=A 1 := by
    intro w hw
    have hwA := hw.2 A ⟨0,rfl⟩
    have hwB := hw.2 B ⟨0,(heq 0 (by decide)).symm⟩
    have hwN := (G.mem_neighborFinset _ _).mpr hw.1
    rw [hN] at hwN
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
    rcases hwN with h | h | h
    · exact h
    · exact False.elim (hA11B (h ▸ hwB))
    · exact False.elim (hB11A (h ▸ hwA))
  intro v
  obtain ⟨g,hg⟩ := hvt (A 0) v
  refine ⟨g (A 1), by simpa only [hg] using universal_map g hp, ?_⟩
  intro w hw
  have hw' : Universal G (A 0) (g.symm w) := by
    have hh := universal_map g.symm hw
    simpa only [←hg,g.symm_apply_apply] using hh
  have he := congrArg g (huniq _ hw')
  simpa using he

noncomputable def mate {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) : V :=
  Classical.choose (hm v)

theorem mate_spec {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    Universal G v (mate hm v) := (Classical.choose_spec (hm v)).1

theorem mate_eq_of_universal {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    {v w : V} (h : Universal G v w) : mate hm v=w :=
  ((Classical.choose_spec (hm v)).2 w h).symm

theorem universal_reverse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (h : Universal G v w) : Universal G w v :=
  ⟨h.1.symm,ThetaTwoCoverage.incidence_reverse hvt h.2⟩

theorem mate_involution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v : V) :
    mate hm (mate hm v)=v := mate_eq_of_universal hm (universal_reverse hvt (mate_spec hm v))

theorem mate_adj {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    G.Adj v (mate hm v) := (mate_spec hm v).1

theorem mate_mem {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    (C : (cycleGraph 12).Copy G) {v : V} (hv : v ∈ Set.range C) :
    mate hm v ∈ Set.range C := (mate_spec hm v).2 C hv

theorem mate_ne {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    v ≠ mate hm v := (mate_adj hm v).ne

theorem mate_on_cycle {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) :
    mate hm (C i)=C (i+1) ∨ mate hm (C i)=C (i+11) := by
  obtain ⟨j,hj⟩ := mate_mem hm C (show C i ∈ Set.range C from ⟨i,rfl⟩)
  have hadj : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by rw [hj]; exact mate_adj hm (C i))
  have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
  rcases hf i j hadj with h | h
  · exact Or.inl (hj.symm.trans (congrArg C h))
  · exact Or.inr (hj.symm.trans (congrArg C h))

theorem mate_forward_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) :
    (mate hm (C (i+1))=C ((i+1)+1)) ↔ ¬ mate hm (C i)=C (i+1) := by
  have hback : ∀ i : Fin 12, (i+1)+11=i := by decide
  have hne : ∀ i : Fin 12, i≠(i+1)+1 := by decide
  constructor
  · intro h hp
    have hr : mate hm (C (i+1))=C i := by rw [← hp,mate_involution hm hvt]
    exact hne i (C.injective (hr.symm.trans h))
  · intro hn
    rcases mate_on_cycle hm hmin C (i+1) with h | h
    · exact h
    · rw [hback] at h
      have hr : mate hm (C i)=C (i+1) := by rw [←h,mate_involution hm hvt]
      exact False.elim (hn hr)

#print axioms hasMate_of_clean_theta_three_missing
#print axioms mate_forward_iff
end ThetaThreeMatching
