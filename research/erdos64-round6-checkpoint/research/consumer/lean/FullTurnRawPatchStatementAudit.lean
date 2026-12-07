import FullTurnRawPatchBridge

namespace FullTurnCertificate
open SimpleGraph Function

/-! This unconditional completeness corollary checks that the raw-data
bridge supplies exactly the semantic inputs expected by the enumerator.
It asserts no termination time or closed finite rejection computation. -/
theorem rawPatch_unpruned_extension {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (p : RawPatchData) (hp : PatchPositive p)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ E : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧
      (Finset.univ,contact)∈enumerateStates (fun _ => true)
        (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
        (patchFaceFunctions p hp) := by
  obtain ⟨E,contact,hc,hfit,hpatterns,_⟩ :=
    rawPatch_extend_at_turn hdeg hmin h16 hn3 hn5 hcover p hp f
  refine ⟨E,contact,hc,?_⟩
  exact unpruned_enumeration_complete contact (patchFaceFunctions p hp)
    (fun A hA => patchFaceFunctions_injective p hp A hA) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
    hfit (patchFaceFunctions_cover p hp)

#print axioms rawPatch_unpruned_extension
end FullTurnCertificate
