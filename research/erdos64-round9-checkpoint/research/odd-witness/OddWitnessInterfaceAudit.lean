import OddSupportSemantics
import FiniteGraphHelpers

namespace OddWitnessInterfaceAudit
open SimpleGraph OddContact
open Fin.NatCast

/-- The standalone scout graph constructor is definitionally compatible. -/
theorem compatible_ground_extension {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (ThetaFiveMissing.natEdgeGraph n es).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ R : EdgeRealization (es ++ cycleEdges12 (cycleLabel contact)) G,
      (∀ u : Fin n, R.labels u.val = f u) ∧
      (∀ i : Fin 12, R.labels (cycleLabel contact i) = E i) :=
  actual_extension_realization es hb f E hc

def compatible_next_patch {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G)
    {n : ℕ} {targetEdges : List (ℕ × ℕ)} {codes : List ℕ}
    (h : NextMapValid es n targetEdges codes) :
    (ThetaFiveMissing.natEdgeGraph n targetEdges).Copy G :=
  nextPatchCopy R.labels R.injective R.adjacent h

def gapContact (i : Fin 12) : Option (Fin 1) := if i = 0 then some 0 else none
def gapEdges : List (ℕ × ℕ) := extensionEdges [] (cycleLabel gapContact)

/-- A real gap in the n+position convention is allowed by the semantics. -/
theorem inactive_gap : 1 ∉ Vertices gapEdges := by decide

theorem gapped_cycle_valid :
    CycleValid gapEdges 9 [0,2,3,4,5,6,7,8,9,10,11,12] := by decide

theorem gapped_cycle_realized {V : Type*} {G : SimpleGraph V}
    (R : EdgeRealization gapEdges G) : cycleGraph 12 ⊑ G :=
  cycle_contained R.labels R.injective R.adjacent gapped_cycle_valid

#print axioms compatible_ground_extension
#print axioms compatible_next_patch
#print axioms inactive_gap
#print axioms gapped_cycle_realized
#print axioms OddContact.clean_theta_of_valid
#print axioms OddContact.false_of_degree_four
#print axioms OddContact.false_of_short_cycle
#print axioms OddContact.false_of_odd_cycle
#print axioms OddContact.contains16_of_valid
#print axioms OddContact.contains32_of_valid
end OddWitnessInterfaceAudit
