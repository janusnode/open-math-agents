import FullTurnRawFastCertificate

/-! A fused complete enumerator with an explicit sound leaf callback. The
callback may use cached labels or pooled witnesses; it must independently
establish LeafEvidence for the actual contact map at every consumed leaf. -/
namespace FullTurnCertificate
open SimpleGraph

def foldStates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α) :
    List (PartialState (Fin n)) → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest

theorem foldStates_append {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs ys : List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]

theorem foldStates_flatMap {n : ℕ} {α β : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs : List β) (f : β → List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]

def foldEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldEnumeration leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateStates prune S m faces) input =
      foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateStates,foldEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateStates,foldEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]

theorem evidence_of_foldStates_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)}
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    {states : List (PartialState (Fin n))} {input rest : α}
    (h : foldStates leaf states input=some rest) {state : PartialState (Fin n)}
    (hm : state∈states) : LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail=some rest := by
        simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm

theorem rawPatch_transitionWith_of_folded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (extensionPruneBool neighbors oracle)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm⟩ := raw_contact_mem_enumerationWith avoid cover p hp
    neighbors oracle hn ho f
  have hfold : foldStates leaf (rawEnumerationWith p hp neighbors oracle) input=some rest := by
    simpa only [rawEnumerationWith,foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hm
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms foldEnumeration_eq
#print axioms evidence_of_foldStates_mem
#print axioms rawPatch_transitionWith_of_folded
end FullTurnCertificate
