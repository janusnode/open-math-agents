import FullTurnMetricPrune
import FullTurnPatchData
import FullTurnEnumeration
namespace FullTurnCertificate
open SimpleGraph
def neighborHintsValid {U : Type*} (H : SimpleGraph U) (neighbors : U → Finset U) : Prop :=
  ∀ u v, v∈neighbors u → H.Adj u v
instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (neighbors : U → Finset U) : Decidable (neighborHintsValid H neighbors) := by
  unfold neighborHintsValid
  infer_instance
end FullTurnCertificate
