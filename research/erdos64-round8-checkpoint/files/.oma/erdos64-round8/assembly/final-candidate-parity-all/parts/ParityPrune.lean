import ArcPruneLiteral
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def parityPrune {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  (List.finRange 12).all (fun i => match state.2 i with
    | none => true
    | some u => match lengths anchor u with
      | none => true
      | some d => decide ((d+i.val)%2=1))

theorem parityPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityPrune anchor lengths (S,m)=true := by
  have hcancel : ∀ i : Fin 12, 1+((i-1).val : Fin 12)=i := by decide
  have hparity : ∀ i : Fin 12, ((i-1).val+i.val)%2=1 := by decide
  unfold parityPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    dsimp only
    cases hr : lengths anchor u with
    | none => rfl
    | some d =>
      simp only [decide_eq_true_eq]
      obtain ⟨p,hp,hlen⟩ := hl anchor u d hr
      have hv : OldPathValid H anchor u p := valid_of_oracle ho hp
      have hEi : E i=f u := (hc i u).mp (hm.forced hi)
      have hEnd : E (1+((i-1).val : Fin 12))=f u := by rw [hcancel i]; exact hEi
      let P : G.Walk (f anchor) (f u) := (oldPathFromValid H anchor u p hv).map f.toHom
      let Q : G.Walk (f anchor) (f u) :=
        ((forwardArc 1 (i-1).val).map E.toHom).copy h1 hEnd
      have hP : P.length=d := by
        simp only [P,Walk.length_map,oldPathFromValid_length,hlen]
      have hQ : Q.length=(i-1).val := by simp [Q]
      have heven := two_colorable_iff_forall_loop_even.mp hbip (f anchor) (P.append Q.reverse)
      have hd : Even (d+(i-1).val) := by
        simpa only [Walk.length_append,Walk.length_reverse,hP,hQ] using heven
      obtain ⟨k,hk⟩ := hd
      have hiParity := hparity i
      omega

def parityArcPrune {U : Type*} [DecidableEq U] (anchor : U)
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  parityPrune anchor lengths state && literalArcPrune lengths state

theorem parityArcPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length) (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityArcPrune anchor lengths (S,m)=true := by
  simp only [parityArcPrune,Bool.and_eq_true]
  exact ⟨parityPrune_sound hbip oracle ho lengths hl anchor f E h1 hc S m hm,
    literalArcPrune_sound hmin oracle ho lengths hl f E hc S m hm⟩

def patchParityAnchor (p : RawPatchData) (hp : PatchPositive p) : Fin p.target.vertexCount :=
  boundedLabels p.target.vertexCount hp.1 p.turn.2.1

theorem rawPatch_transition_of_parityArcFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (parityArcPrune (patchParityAnchor p hp) lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_,h1,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hmem := enumerateContacts_complete contact (parityArcPrune (patchParityAnchor p hp) lengths)
    (fun S m hfit => parityArcPrune_sound avoid.girth avoid.bipartite oracle ho lengths hl
      (patchParityAnchor p hp) f E h1 hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  have hfold : foldStates leaf
      (enumerateStates (parityArcPrune (patchParityAnchor p hp) lengths)
        (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some rest := by
    simpa only [foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hmem
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

theorem rawPatch_transition_of_parityArcEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets
      (parityArcPrune (patchParityAnchor p hp) lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_,h1,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀ F∈faces, Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀ F∈faces, ∃ pattern : OverlapPattern,
      ∀ i j, contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => parityArcPrune_sound avoid.girth avoid.bipartite oracle ho lengths hl
      (patchParityAnchor p hp) f E h1 hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms parityPrune_sound
#print axioms parityArcPrune_sound
#print axioms rawPatch_transition_of_parityArcFolded
#print axioms rawPatch_transition_of_parityArcEvidence
end FullTurnCertificate
