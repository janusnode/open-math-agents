import FullTurnRawCatalogueOrder
import ThetaTwoCoverage

/-! The precise final graph-theorem interface. These composition lemmas
keep all22 local certificate consequences explicit; they do not assert
those remaining ground equalities are already checked. -/

namespace FullTurnCertificate
open SimpleGraph

theorem theta_two_redundancy_from_checked_stages {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (hcover : FullTurnCoverage G)
    (stages : AvoidsWitnesses G → FullTurnCoverage G →
      ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
        ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    DodecagonTheta.CleanTheta G 3 ∨ DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h3 : DodecagonTheta.CleanTheta G 3
  · exact Or.inl h3
  · by_cases h5 : DodecagonTheta.CleanTheta G 5
    · exact Or.inr (Or.inl h5)
    · by_cases h32 : cycleGraph 32 ⊑ G
      · exact Or.inr (Or.inr h32)
      · have avoid : AvoidsWitnesses G :=
          ⟨fun v => (hdeg v).le,hmin,hbip,h16,h32,h3,h5⟩
        exact False.elim
          (thetaTwo_excluded_of_raw_local_closures avoid hcover hdeg (stages avoid hcover) htheta)

theorem vertex_transitive_theta_two_redundancy_from_checked_stages
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (stages : AvoidsWitnesses G → FullTurnCoverage G →
      ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
        ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    DodecagonTheta.CleanTheta G 3 ∨ DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  have hcover : FullTurnCoverage G :=
    ThetaTwoCoverage.all_two_paths_of_clean_theta_two G hdeg hvt hmin htheta
  exact theta_two_redundancy_from_checked_stages hdeg hmin hbip h16 hcover stages htheta

theorem cycle32_of_pure_theta_two_from_checked_stages
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (h3 : ¬ DodecagonTheta.CleanTheta G 3)
    (h5 : ¬ DodecagonTheta.CleanTheta G 5)
    (stages : AvoidsWitnesses G → FullTurnCoverage G →
      ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
        ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G)
    (htheta : DodecagonTheta.CleanTheta G 2) : cycleGraph 32 ⊑ G := by
  rcases vertex_transitive_theta_two_redundancy_from_checked_stages hdeg hvt hmin hbip h16 stages htheta with
    h | h | h
  · exact False.elim (h3 h)
  · exact False.elim (h5 h)
  · exact h

#print axioms theta_two_redundancy_from_checked_stages
#print axioms vertex_transitive_theta_two_redundancy_from_checked_stages
end FullTurnCertificate
