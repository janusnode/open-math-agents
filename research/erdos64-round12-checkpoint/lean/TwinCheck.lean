import TwinMirror
/-!
# The last possible contact in the unique-frame case

A common interval and its reflection must have the same slot data.
An opposite pair is also invariant under swapping. Non-opposite
pairs generate a translated contact whose interval at the intervening
face is disjoint from the first one. A contact of just one slot
can also be re-centered on a neighboring face.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

set_option synthInstance.maxSize 4096 in
theorem remaining : ∀ i : Slot, ∀ p ∈ casesFor i, p.w.val ≤ 1 →
    p=p.mirror.sym →
    (i+i=0 → p=p.sym) →
    (i+i≠0 → space p p) →
    (p.w=0 → i=p.s) →
    Quad (gate 0) p p (gate (i+i)).sym →
    i=5 ∧ p=⟨5,5,0⟩ := by
  decide +kernel

end Twenty.Twin
