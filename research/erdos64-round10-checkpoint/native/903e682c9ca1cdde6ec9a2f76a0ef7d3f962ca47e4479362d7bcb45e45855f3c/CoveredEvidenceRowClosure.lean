import C3ClosedList
import CoveredEvidenceRow
namespace CoveredContact
open SimpleGraph OddContact

theorem CertifiedEvidenceRow.close {n : ℕ} (row : CertifiedEvidenceRow n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (closed : ClosedList G row.targets) : ¬(natEdgeGraph n row.edges) ⊑ G := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := row.next_copy avoid h5 hturn f
  exact closed target (List.mem_of_getElem? ht) hcopy

#print axioms CertifiedEvidenceRow.close
end CoveredContact
