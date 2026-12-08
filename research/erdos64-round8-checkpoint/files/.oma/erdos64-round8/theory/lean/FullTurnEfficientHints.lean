import FullTurnHintInputs
namespace FullTurnCertificate
open SimpleGraph
def HopEntryAdjacent {U : Type*} (H : SimpleGraph U) (hop : U → U → Option U)
    (u v : U) : Prop :=
  match hop u v with
  | none => True
  | some w => u=v ∨ H.Adj u w
instance {U : Type*} [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hop : U → U → Option U) (u v : U) : Decidable (HopEntryAdjacent H hop u v) := by
  unfold HopEntryAdjacent
  cases hop u v <;> infer_instance
theorem adjacent_hops_of_entries {U : Type*} (H : SimpleGraph U)
    (hop : U → U → Option U) (h : ∀u v, HopEntryAdjacent H hop u v) :
    ∀u v w,u≠v → hop u v=some w → H.Adj u w := by
  intro u v w hne hw
  have hh := h u v
  simp only [HopEntryAdjacent,hw] at hh
  exact hh.resolve_left hne
end FullTurnCertificate
