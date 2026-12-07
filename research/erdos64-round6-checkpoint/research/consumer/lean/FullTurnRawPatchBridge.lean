import FullTurnPatchData
import FullTurnCoverageBridge
import FullTurnEnumeration

/-! Checked raw finite data supplies the universal exact-contact and root
Fits invariants required by the complete enumerator. No pruning predicate,
next-state map, or closed certificate result is assumed in this bridge. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def patchFaceFunction (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (i : Fin 12) : Fin p.target.vertexCount :=
  boundedLabels p.target.vertexCount hp.1 (codeAt c i)

def patchFaceFunctions (p : RawPatchData) (hp : PatchPositive p) :
    List (Fin 12 → Fin p.target.vertexCount) := p.faces.map (patchFaceFunction p hp)

def patchRootAssignment (p : RawPatchData) (hp : PatchPositive p)
    (i : Fin 12) : Option (Fin p.target.vertexCount) :=
  if i=0 then some (boundedLabels p.target.vertexCount hp.1 p.turn.1)
  else if i=1 then some (boundedLabels p.target.vertexCount hp.1 p.turn.2.1)
  else if i=2 then some (boundedLabels p.target.vertexCount hp.1 p.turn.2.2)
  else none

theorem patchFaceFunctions_injective (p : RawPatchData) (hp : PatchPositive p)
    (A : Fin 12 → Fin p.target.vertexCount) (hA : A∈patchFaceFunctions p hp) :
    Injective A := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hA
  exact (patchFaceCopy p hp c hc).injective

private theorem mem_supportAfter_of_initial {U : Type*} [DecidableEq U]
    {S : Finset U} (faces : List (Fin 12 → U)) {u : U} (hu : u∈S) :
    u∈supportAfter S faces := by
  induction faces generalizing S with
  | nil => exact hu
  | cons A rest ih => exact ih (Finset.mem_union_left _ hu)

private theorem mem_supportAfter_of_face {U : Type*} [DecidableEq U]
    (S : Finset U) {faces : List (Fin 12 → U)} {A : Fin 12 → U}
    (hA : A∈faces) {u : U} (hu : u∈cycleSupport A) :
    u∈supportAfter S faces := by
  induction faces generalizing S with
  | nil => simp at hA
  | cons B rest ih =>
    rcases List.mem_cons.mp hA with hA | hA
    · subst A
      exact mem_supportAfter_of_initial rest (Finset.mem_union_right _ hu)
    · exact ih (S∪cycleSupport B) hA

/-- All old labels are covered by the positive input's displayed faces. -/
theorem patchFaceFunctions_cover (p : RawPatchData) (hp : PatchPositive p) :
    supportAfter (assignmentSupport (patchRootAssignment p hp))
      (patchFaceFunctions p hp)=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  obtain ⟨c,hc,i,hi⟩ := patchFaces_cover p hp u
  apply mem_supportAfter_of_face _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  apply Finset.mem_image.mpr
  exact ⟨i,Finset.mem_univ _,hi⟩

/-- Every actual realization of a positive raw patch has an exact extension
at its selected turn. The complete old contact record fits the forced root
assignment, and has a complete allowed overlap pattern with every face. -/
theorem rawPatch_extend_at_turn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ E : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧
      Fits contact (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) ∧
      (∀ A∈patchFaceFunctions p hp, ∃ pattern : OverlapPattern,
        ∀ i j, contact i=some (A j) ↔ OverlapRel pattern i j) ∧
      E 0=f (boundedLabels p.target.vertexCount hp.1 p.turn.1) ∧
      E 1=f (boundedLabels p.target.vertexCount hp.1 p.turn.2.1) ∧
      E 2=f (boundedLabels p.target.vertexCount hp.1 p.turn.2.2) := by
  classical
  let K := {c : List ℕ // c∈p.faces}
  let A : K → (cycleGraph 12).Copy (natEdgeGraph p.target.vertexCount p.target.edges) :=
    fun c => patchFaceCopy p hp c.val c.property
  obtain ⟨hxv,hvy,hxy⟩ := patchTurn_adjacent p hp
  obtain ⟨E,contact,patterns,h0,h1,h2,hc,hc0,hc1,hc2,hpatterns,_⟩ :=
    extend_at_turn hdeg hmin h16 hn3 hn5 hcover f A
      (boundedLabels p.target.vertexCount hp.1 p.turn.1)
      (boundedLabels p.target.vertexCount hp.1 p.turn.2.1)
      (boundedLabels p.target.vertexCount hp.1 p.turn.2.2) hxv hvy hxy
      (fun c => patchFace_missing_support p hp c.val c.property)
  refine ⟨E,contact,hc,?_,?_,h0,h1,h2⟩
  · apply fits_of_extends (exactContacts_oldInjective E.injective hc)
    intro i u hi
    by_cases hi0 : i=0
    · subst i
      have hu : boundedLabels p.target.vertexCount hp.1 p.turn.1=u := by
        simpa [patchRootAssignment] using hi
      subst u
      exact hc0
    · by_cases hi1 : i=1
      · subst i
        have hu : boundedLabels p.target.vertexCount hp.1 p.turn.2.1=u := by
          simpa [patchRootAssignment] using hi
        subst u
        exact hc1
      · by_cases hi2 : i=2
        · subst i
          have hu : boundedLabels p.target.vertexCount hp.1 p.turn.2.2=u := by
            simpa [patchRootAssignment] using hi
          subst u
          exact hc2
        · simp [patchRootAssignment,hi0,hi1,hi2] at hi
  · intro B hB
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hB
    exact ⟨patterns ⟨c,hc⟩,hpatterns ⟨c,hc⟩⟩

#print axioms patchFaceFunctions_injective
#print axioms patchFaceFunctions_cover
#print axioms rawPatch_extend_at_turn
end FullTurnCertificate
