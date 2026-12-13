import TwinChoices
/-!
# Three mutually contacting neighbors are impossible

The tests only inspect the alignment of equal vertices and the mixed
lengths around triangles and quadrangles. The auxiliary test 'coherent'
says that the first common vertex of A and B has only one name on C.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

def coherent (p q r : Pin) : Prop :=
  (p.r-q.r).val < q.width →
    (p.s-r.r).val < r.width ∧ p.s-r.r=p.r-q.r+q.s-r.s

def compatible (p q r : Pin) : Prop :=
  coherent p q r ∧ coherent q p r.sym ∧
  coherent p.sym r q ∧ coherent r p.sym q.sym ∧
  coherent q.sym r.sym p ∧ coherent r.sym q.sym p.sym ∧
  Tri p r q.sym

def possible (i j : Slot) (p q r : Pin) : Prop :=
  compatible p q r ∧
  Quad (gate 0) p r (gate j).sym ∧
  Quad (gate 0) q r.sym (gate i).sym ∧
  Quad (gate i) p.sym q (gate j).sym

def sibling : Pin := ⟨9,9,2⟩

instance (p q r : Pin) : Decidable (coherent p q r) := by unfold coherent;infer_instance
instance (p q r : Pin) : Decidable (compatible p q r) := by unfold compatible;infer_instance
instance (i j : Slot) (p q r : Pin) : Decidable (possible i j p q r) := by unfold possible;infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem noSibling : ∀ d : Slot, ∀ p ∈ casesFor d, ∀ q ∈ casesFor d,
    ¬ compatible sibling p q := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem noThree : ∀ i j : Slot, i.val < j.val →
    ∀ p ∈ casesFor i, ∀ q ∈ casesFor j, ∀ r ∈ casesFor (j-i),
    ¬ possible i j p q r := by
  decide +kernel

end Twenty.Twin
#print axioms Twenty.Twin.noThree
