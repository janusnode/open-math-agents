import C3SourceGraph
import C3Row00

/-! A fully checked actual-graph refinement for exactly the false/true
30-vertex descendant. The nine catalogued next targets remain to be closed; the checked stream
uses only its first four, but this theorem exposes the whole suffix. It
does not claim the retained descendant or Erdős64 is solved. -/
namespace CoveredThetaThree
open SimpleGraph

theorem initial_transition {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ThetaThreeCore.GoodG G)
    (h5 : ¬ThetaThreeCore.CleanTheta G 5)
    (hturn : ThetaThreeCore.FullTurns G)
    (f : (ThetaThreeCore.k4NextGraph false true).Copy G) :
    cycleGraph 32 ⊑ G ∨ ∃ (index : ℕ) (target : OddContact.NextTarget),
      (C3Targets.targets.drop 1)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  classical
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inl h32
  · apply Or.inr
    have avoid : OddContact.AvoidsBadWitnesses G := {
      degree := fun v => (hG.hdeg v).le
      girth := fun v q hq => hG.girth12 q hq
      bipartite := hG.hbip
      no16 := hG.h16
      no32 := h32
    }
    exact C3Row00.row.next_copy avoid h5 hturn (sourceCopy f)

#print axioms initial_transition
end CoveredThetaThree
