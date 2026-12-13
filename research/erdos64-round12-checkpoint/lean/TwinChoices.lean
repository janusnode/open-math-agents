import TwinMixed
/-!
# All contacts between two exterior neighbors

For distance d along the central face, both degrees of freedom in
the relative positions and the length of the overlap are finite.
The generated list is only an upper bound and is checked below.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

/-- Candidate contacts at each forward distance in matching slots.
The third coordinate is one less than the number of common slots. -/
def casesFor (d : Slot) : List Pin := match d.val with
  | 1 => []
  | 2 => [⟨5,5,0⟩, ⟨6,4,0⟩]
  | 3 => [⟨5,4,0⟩, ⟨6,3,0⟩, ⟨6,5,0⟩, ⟨7,4,0⟩, ⟨5,4,1⟩, ⟨6,3,1⟩]
  | 4 => [⟨5,3,0⟩, ⟨6,2,0⟩, ⟨6,4,0⟩, ⟨7,3,0⟩, ⟨7,5,0⟩, ⟨8,4,0⟩, ⟨5,3,1⟩, ⟨5,4,1⟩, ⟨6,2,1⟩, ⟨6,4,1⟩, ⟨7,3,1⟩, ⟨5,3,2⟩, ⟨6,2,2⟩]
  | 5 => [⟨2,5,0⟩, ⟨3,6,0⟩, ⟨4,7,0⟩, ⟨5,2,0⟩, ⟨5,5,0⟩, ⟨5,8,0⟩, ⟨6,3,0⟩, ⟨7,4,0⟩, ⟨8,5,0⟩, ⟨2,5,1⟩, ⟨3,6,1⟩, ⟨4,4,1⟩, ⟨4,7,1⟩, ⟨5,2,1⟩, ⟨5,5,1⟩, ⟨6,3,1⟩, ⟨7,4,1⟩, ⟨2,5,2⟩, ⟨3,6,2⟩, ⟨4,4,2⟩, ⟨5,2,2⟩, ⟨6,3,2⟩, ⟨2,5,3⟩, ⟨5,2,3⟩]
  | 6 => [⟨2,6,0⟩, ⟨3,5,0⟩, ⟨3,7,0⟩, ⟨4,6,0⟩, ⟨4,8,0⟩, ⟨5,7,0⟩, ⟨2,6,1⟩, ⟨3,5,1⟩, ⟨3,7,1⟩, ⟨4,5,1⟩, ⟨4,6,1⟩, ⟨2,6,2⟩, ⟨3,5,2⟩]
  | 7 => [⟨3,6,0⟩, ⟨4,5,0⟩, ⟨4,7,0⟩, ⟨5,6,0⟩, ⟨3,6,1⟩, ⟨4,5,1⟩]
  | 8 => [⟨4,6,0⟩, ⟨5,5,0⟩]
  | 9 => []
  | _ => []

def inner (i : Slot) (w : Fin 5) := 1 ≤ i.val ∧ i.val+w.val+1 ≤ 10
instance (i : Slot) (w : Fin 5) : Decidable (inner i w) := by unfold inner;infer_instance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
theorem bounds : ∀ d : Slot, d ≠ 0 → ∀ r s : Slot, ∀ w : Fin 5,
    inner r w → inner s w →
    Tri (gate 0) ⟨r,s,w⟩ (gate d).sym →
    (⟨r,s,w⟩ : Pin) ∈ casesFor d := by
  decide +kernel

end Twenty.Twin
