import FullTurnHintInputs
import FullTurnCertificateConsumer
import FullTurnRawPatchBridge

/-! Generic checked raw-patch transitions.  Concrete certificate equalities,
positive neighbor hints and valid path oracles remain explicit obligations.
Once these are kernel-proved, every actual embedding transitions to a checked
next patch; there is no assumption that an untrusted Boolean search is complete. -/

namespace FullTurnCertificate
open SimpleGraph

def rawEnumeration (p : RawPatchData) (hp : PatchPositive p) :
    List (PartialState (Fin p.target.vertexCount)) :=
  enumerateStates (rawPrune p) (assignmentSupport (patchRootAssignment p hp))
    (patchRootAssignment p hp) (patchFaceFunctions p hp)

theorem raw_contact_mem_enumeration {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintNeighbors p))
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintOracle p))
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ E : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧ (Finset.univ,contact)∈rawEnumeration p hp := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 hcover p hp f
  refine ⟨E,contact,hc,?_⟩
  exact enumerateContacts_complete contact (rawPrune p)
    (fun S m hfit => extensionPruneBool_sound avoid.degree avoid.girth
      (rawHintNeighbors p) hn (rawHintOracle p) ho f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)

theorem rawPatch_transition_of_checked {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintNeighbors p))
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintOracle p))
    (targets : List NextTarget) (input : List Char)
    (checked : checkStates targets p.target.edges (rawEnumeration p hp) input=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm⟩ := raw_contact_mem_enumeration avoid hcover p hp hn ho f
  exact next_of_checked_actual_contact checked avoid hp.2.1 f E hc hm

theorem rawPatch_excluded_of_checked {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintNeighbors p))
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) (rawHintOracle p))
    (targets : List NextTarget) (input : List Char)
    (checked : checkStates targets p.target.edges (rawEnumeration p hp) input=some [])
    (hnext : ClosesTargets G targets) :
    ¬ (natEdgeGraph p.target.vertexCount p.target.edges) ⊑ G := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ :=
    rawPatch_transition_of_checked avoid hcover p hp hn ho targets input checked f
  exact hnext index target ht hcopy

#print axioms raw_contact_mem_enumeration
#print axioms rawPatch_transition_of_checked
#print axioms rawPatch_excluded_of_checked
end FullTurnCertificate
