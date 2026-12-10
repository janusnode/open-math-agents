import Mathlib
namespace LegalCertificateSyntax

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def finite_fact_box : PLift (∀ x : Fin 16, x.val<16) :=
  ⟨by decide +kernel⟩

theorem finite_fact : ∀ x : Fin 16, x.val<16 := finite_fact_box.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def list_fact_box : PLift ((List.finRange 12).length=12) :=
  ⟨by decide +kernel⟩

theorem list_fact : (List.finRange 12).length=12 := list_fact_box.down

#print axioms finite_fact_box
#print axioms finite_fact
#print axioms list_fact_box
#print axioms list_fact
end LegalCertificateSyntax
