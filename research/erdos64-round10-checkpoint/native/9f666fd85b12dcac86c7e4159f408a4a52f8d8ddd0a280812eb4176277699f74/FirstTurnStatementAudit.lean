import FirstTurnNormalization
import SaturatedK4Extension

/-! Named-definition audit against the existing covered-theta3 branch.
The fixed catalogue is an output, never an ambient hypothesis or callback. -/
namespace ThetaThreeFirstTurn
open SimpleGraph OddContact

theorem first_turn_normalization_named {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ThetaThreeCore.FullTurns G)
    (h5 : ¬ThetaThreeCore.CleanTheta G 5) (hthree : ThetaThreeCore.CleanTheta G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ (index : ℕ) (target : NextTarget),
      Targets.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  first_turn_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree

#print axioms first_turn_normalization_named
end ThetaThreeFirstTurn
