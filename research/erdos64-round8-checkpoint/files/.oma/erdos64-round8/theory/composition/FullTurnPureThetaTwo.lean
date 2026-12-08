import FullTurnCheckedStages
import PureThetaTwoStatement
namespace FullTurnCertificate
open SimpleGraph
theorem theta_two_redundancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (hcover : FullTurnCoverage G)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    DodecagonTheta.CleanTheta G 3 ∨ DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G :=
  theta_two_redundancy_from_checked_stages hdeg hmin hbip h16 hcover
    all_raw_checked_local_closures htheta
theorem pure_theta_two_coverage_statement : PureThetaTwoCoverageStatement := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hcover htheta h3 h5
  have hmin := girth_twelve_of_bipartite_and_four_exclusions hbip h4 h6 h8 h10
  rcases theta_two_redundancy hdeg hmin hbip h16 hcover htheta with h | h | h
  · exact False.elim (h3 h)
  · exact False.elim (h5 h)
  · exact h
end FullTurnCertificate
