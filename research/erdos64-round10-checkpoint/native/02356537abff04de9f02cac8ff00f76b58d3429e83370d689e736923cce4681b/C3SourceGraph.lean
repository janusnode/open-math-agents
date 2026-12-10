import C3Targets
import K4FourTransition

/-! The exact retained 30-vertex model is matched by adjacency; no search
isomorphism or finite graph diagnostic is trusted. -/
namespace CoveredThetaThree
open SimpleGraph Function

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem source_adj : ∀ u v : Fin 30,
    (ThetaThreeCore.k4NextGraph false true).Adj u v ↔
      (OddContact.natEdgeGraph 30 C3Targets.edges00).Adj u v := by
  change ∀ u v : Fin 30,
    (u≠v ∧ ThetaThreeCore.hasEdge (ThetaThreeCore.k4NextEdges false true) u.val v.val=true) ↔
      (u≠v ∧ ((u.val,v.val)∈C3Targets.edges00 ∨ (v.val,u.val)∈C3Targets.edges00))
  intro u
  fin_cases u <;> decide

def sourceCopy {V : Type*} {G : SimpleGraph V}
    (f : (ThetaThreeCore.k4NextGraph false true).Copy G) :
    (OddContact.natEdgeGraph 30 C3Targets.edges00).Copy G where
  toHom := {
    toFun := f
    map_rel' := by
      intro u v h
      exact f.toHom.map_rel' ((source_adj u v).mpr h)
  }
  injective' := f.injective

#print axioms source_adj
#print axioms sourceCopy
end CoveredThetaThree
