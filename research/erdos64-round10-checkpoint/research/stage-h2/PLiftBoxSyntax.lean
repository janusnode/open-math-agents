import Lean
namespace Seed0BoxSyntax
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def box : PLift ((2+2=4) ∧ ∀ v : Fin 4, v.val<4) := ⟨by decide +kernel⟩
theorem unboxed : (2+2=4) ∧ ∀ v : Fin 4, v.val<4 := box.down
#print axioms unboxed
end Seed0BoxSyntax
