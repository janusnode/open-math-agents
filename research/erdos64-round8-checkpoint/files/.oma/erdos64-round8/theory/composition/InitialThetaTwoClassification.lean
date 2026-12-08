import InitialThetaTwoClassificationData
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
theorem initial_unpruned_patch_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (targets : List NextTarget) (input : List Char)
    (checked : checkStates targets p.target.edges
      (enumerateStates (fun _ => true)
        (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn
    avoid.degree avoid.girth avoid.no16 avoid.noTheta3 avoid.noTheta5 hcover p hp f
  have hmem := unpruned_enumeration_complete contact (patchFaceFunctions p hp)
    (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  exact next_of_checked_actual_contact checked avoid hp.2.1 f E hc hmem
theorem initial_triple_to_seed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (target : NextTarget) (ht : target∈initialTripleTargets)
    (f : (natEdgeGraph target.vertexCount target.edges).Copy G) :
    ∃ (index : ℕ) (seed : NextTarget), initialRawSeedTargets[index]?=some seed ∧
      (natEdgeGraph seed.vertexCount seed.edges) ⊑ G := by
  simp only [initialTripleTargets,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact initial_unpruned_patch_transition avoid hcover initialTriple2
      initialTriple2_positive initialRawSeedTargets initialD2Stream.toList initialD2_checked f
  · exact initial_unpruned_patch_transition avoid hcover initialTriple6
      initialTriple6_positive initialRawSeedTargets initialD6Stream.toList initialD6_checked f
theorem initialThetaTwo_to_raw_seed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∃ (index : ℕ) (seed : NextTarget), initialRawSeedTargets[index]?=some seed ∧
      (natEdgeGraph seed.vertexCount seed.edges) ⊑ G := by
  obtain ⟨f,E,contact,hc,_,_,hmem⟩ := initialThetaTwo_enumerated_extension
    hdeg avoid.girth htheta avoid.no16 avoid.noTheta3 avoid.noTheta5 hcover
  obtain ⟨index,target,ht,⟨g⟩⟩ := next_of_checked_actual_contact initialC_checked avoid
    (by decide : ∀ e∈initialThetaTwoEdges, e.1<22 ∧ e.2<22 ∧ e.1≠e.2) f E hc hmem
  exact initial_triple_to_seed avoid hcover target (List.mem_of_getElem? ht) g
theorem initialThetaTwo_excluded_of_seed_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (hseeds : ClosesTargets G initialRawSeedTargets) :
    ¬ DodecagonTheta.CleanTheta G 2 := by
  intro htheta
  obtain ⟨index,seed,ht,hcopy⟩ := initialThetaTwo_to_raw_seed avoid hcover hdeg htheta
  exact hseeds index seed ht hcopy
end FullTurnCertificate
