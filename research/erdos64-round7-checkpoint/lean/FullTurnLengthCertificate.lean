import FullTurnLengthPrune
import FullTurnFoldChecker

/-! A complete extension search may use the necessary scalar-length and degree
conditions alone. This admits at least every actual contact map; each concrete
output stream must still be checked in full, with no remainder. -/
namespace FullTurnCertificate
open SimpleGraph

def lengthDegreePrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2 && degreePruneBool neighbors state.2

theorem lengthDegreePrune_sound {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀v,G.degree v≤3)
    (hmin : ∀v (r : G.Walk v v),r.IsCycle → 12≤r.length)
    (neighbors : U → Finset U) (hn : ∀u v,v∈neighbors u → H.Adj u v)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : lengthDegreePrune neighbors lengths (S,m)=true := by
  simp only [lengthDegreePrune,Bool.and_eq_true]
  exact ⟨lengthPruneBool_of_metricPruneBool oracle lengths hl m
      (metricPruneBool_sound hmin oracle ho f E hc hm),
    degreePruneBool_sound hdeg neighbors hn f E hc hm⟩

def rawLengthEnumeration (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ) :
    List (PartialState (Fin p.target.vertexCount)) :=
  enumerateStates (lengthDegreePrune neighbors lengths)
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
    (patchFaceFunctions p hp)

theorem raw_contact_mem_lengthEnumeration {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃E : (cycleGraph 12).Copy G, ∃contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧ (Finset.univ,contact)∈rawLengthEnumeration p hp neighbors lengths := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  refine ⟨E,contact,hc,?_⟩
  exact enumerateContacts_complete contact (lengthDegreePrune neighbors lengths)
    (fun S m hfit => lengthDegreePrune_sound avoid.degree avoid.girth
      neighbors hn oracle ho lengths hl f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)

theorem rawPatch_transitionWith_of_lengthChecked {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (input : List Char)
    (checked : checkStates targets p.target.edges (rawLengthEnumeration p hp neighbors lengths) input=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ, ∃target : NextTarget, targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm⟩ := raw_contact_mem_lengthEnumeration avoid cover p hp
    neighbors oracle lengths hn ho hl f
  exact next_of_checked_actual_contact checked avoid hp.2.1 f E hc hm

theorem rawPatch_transitionWith_of_lengthFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (lengthDegreePrune neighbors lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ, ∃target : NextTarget, targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm⟩ := raw_contact_mem_lengthEnumeration avoid cover p hp
    neighbors oracle lengths hn ho hl f
  have hfold : foldStates leaf (rawLengthEnumeration p hp neighbors lengths) input=some rest := by
    simpa only [rawLengthEnumeration,foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hm
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms lengthDegreePrune_sound
#print axioms raw_contact_mem_lengthEnumeration
#print axioms rawPatch_transitionWith_of_lengthChecked
#print axioms rawPatch_transitionWith_of_lengthFolded
end FullTurnCertificate
