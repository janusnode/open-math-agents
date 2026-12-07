import FullTurnRawFastCertificate

/-! Explicit row tables keep repeated finite lookups small. The table remains
untrusted: positive adjacency is kernel checked before any pruning use. -/
namespace FullTurnCertificate
open SimpleGraph

def rowHintHop {n : ℕ} (rows : Array (Array ℕ)) (u v : Fin n) : Option (Fin n) :=
  let w := (((rows[u.val]?).getD #[])[v.val]?).getD 63
  if h : w<n then some ⟨w,h⟩ else none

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

#print axioms adjacent_hops_of_entries
end FullTurnCertificate
