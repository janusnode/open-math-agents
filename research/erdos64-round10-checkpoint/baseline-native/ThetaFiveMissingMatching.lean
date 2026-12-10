import ThetaTripleMissingPublic

/-! A clean theta5 plus failure of ordered C12 coverage supplies the existing
round6 canonical matching. No theta3 exclusion or full-coverage premise is used.
Reuses the checked Janus round6 branch-missing and matching theory. -/
namespace ThetaFiveMissingMatching
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

theorem exists_bad_of_missing {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w) :
    ∃ v, ¬ThetaTwoCoverage.TurnSupport G v := by
  classical
  by_contra hn
  have full : ∀ v, ThetaTwoCoverage.TurnSupport G v := by
    intro v
    by_contra hv
    exact hn ⟨v,hv⟩
  apply hmissing
  intro u v w huv hvw huw
  obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
  obtain ⟨D,h0,h1,h2,_⟩ := ThetaTwoCoverage.align_two_path hmin C huv hvw huw hu hv hw
  exact ⟨D,h0,h1,h2⟩

theorem hasMate_of_theta_five_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) : HasMate G := by
  obtain ⟨A,B,hmem,heq⟩ := htheta
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    rintro ⟨i,hi⟩
    have hi5 := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i = 11 := B.injective ((heq i hi5).symm.trans hi)
    subst i
    omega
  exact ThetaTripleMissing.hasMate_of_branch_missing G hdeg hvt A B
    (heq 0 (by decide)) (heq 1 (by decide)) hA11B hB11A
    (exists_bad_of_missing hmin hmissing)

theorem canonical_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) :
    ∃ m : V → V,
      (∀ v, G.Adj v (m v)) ∧ Function.Involutive m ∧
      (∀ C : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        m (C i) = C (i+1) ∨ m (C i) = C (i+11)) ∧
      (∀ C : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        (m (C (i+1)) = C ((i+1)+1)) ↔ ¬m (C i) = C (i+1)) := by
  let hm := hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta
  refine ⟨mate hm,mate_adj hm,mate_involution hm hvt,?_,?_⟩
  · exact fun C i => mate_on_cycle hm hmin C i
  · exact fun C i => mate_forward_iff hm hvt hmin C i

theorem hasMate_of_forbidden_theta_five_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) : HasMate G :=
  hasMate_of_theta_five_missing G hdeg hvt
    (ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10) hmissing htheta

#print axioms hasMate_of_theta_five_missing
#print axioms canonical_matching
#print axioms hasMate_of_forbidden_theta_five_missing
end ThetaFiveMissingMatching
