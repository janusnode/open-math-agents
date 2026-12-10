import CoveredActualRow

/-! A finite backward induction has no ambient transition callbacks. Every
row supplies its own checked finite stream and actual-turn construction. -/
namespace CoveredContact
open SimpleGraph OddContact

def ClosedList {V : Type*} (G : SimpleGraph V) (L : List NextTarget) : Prop :=
  ∀ target∈L, ¬(natEdgeGraph target.vertexCount target.edges) ⊑ G

theorem closedList_nil {V : Type*} {G : SimpleGraph V} : ClosedList G [] := by
  intro target ht
  cases ht

theorem closedList_cons {V : Type*} {G : SimpleGraph V} {t : NextTarget}
    {L : List NextTarget} (ht : ¬(natEdgeGraph t.vertexCount t.edges) ⊑ G)
    (hL : ClosedList G L) : ClosedList G (t::L) := by
  intro target hm
  rcases List.mem_cons.mp hm with he | he
  · subst target
    exact ht
  · exact hL target he

theorem CertifiedRow.close {n : ℕ} (row : CertifiedRow n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (closed : ClosedList G row.targets) : ¬(natEdgeGraph n row.edges) ⊑ G := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := row.next_copy avoid h5 hturn f
  exact closed target (List.mem_of_getElem? ht) hcopy

#print axioms CertifiedRow.close
end CoveredContact
