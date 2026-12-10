import Mathlib

namespace R10BoxedProofSyntaxPilot
def RowGood (u : Fin 2) : Prop := ∀ v : Fin 2, u.val + v.val = v.val + u.val
instance (u : Fin 2) : Decidable (RowGood u) := by unfold RowGood; infer_instance

def b0 : PLift (RowGood 0) := ⟨by decide +kernel⟩
def b1 : PLift (RowGood 1) := ⟨by decide +kernel⟩

theorem all_rows : ∀ u : Fin 2, RowGood u := by
  intro u
  fin_cases u
  · exact b0.down
  · exact b1.down

#print axioms all_rows
end R10BoxedProofSyntaxPilot
