import OddLeafEvidence
import OddFilteredEnumeration

/-! Checked Janus R8 fold, generalized to an arbitrary leaf predicate and
adapted to the complete odd-overlap/phase-filtered enumeration. -/
namespace OddContact

def foldStates {σ α : Type*} (leaf : σ → α → Option α) : List σ → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest

theorem foldStates_append {σ α : Type*} (leaf : σ → α → Option α)
    (xs ys : List σ) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]

theorem foldStates_flatMap {σ α β : Type*} (leaf : σ → α → Option α)
    (xs : List β) (f : β → List σ) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]

theorem evidence_of_foldStates_mem {σ α : Type*} {leaf : σ → α → Option α}
    {Evidence : σ → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {states : List σ} {input rest : α} (h : foldStates leaf states input = some rest)
    {state : σ} (hm : state ∈ states) : Evidence state := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail = some rest := by simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm

def foldFilteredEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => ((candidatePatterns A m).filter (allow A)).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFilteredEnumeration leaf allow prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldFilteredEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateFilteredStates allow prune S m faces) input =
      foldFilteredEnumeration leaf allow prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]

theorem evidence_of_foldFilteredEnumeration_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α} {Evidence : PartialState (Fin n) → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input rest : α}
    (h : foldFilteredEnumeration leaf allow prune S m faces input = some rest)
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) : Evidence state := by
  have hstates : foldStates leaf (enumerateFilteredStates allow prune S m faces) input = some rest := by
    rwa [foldFilteredEnumeration_eq]
  exact evidence_of_foldStates_mem hleaf hstates hm

def checkEnumeration {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (known : List (List ℕ))
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n))
    (input : List Char) : Option (List Char) :=
  foldFilteredEnumeration
    (fun state => checkLeaf targets (extensionEdges edges (cycleLabel state.2)) known (cycleLabel state.2))
    allow prune S m faces input

/-- Ground row certificates require exactly an empty unconsumed tail. -/
theorem leafEvidence_of_exact_enumeration_mem {n : ℕ}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)} {known : List (List ℕ)}
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input : List Char}
    (h : checkEnumeration targets edges known allow prune S m faces input = some [])
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
      (KnownCodeSupport known (cycleLabel state.2)) := by
  exact evidence_of_foldFilteredEnumeration_mem
    (fun _ _ _ hc => leafEvidence_of_checked hc) h hm

#print axioms evidence_of_foldStates_mem
#print axioms foldFilteredEnumeration_eq
#print axioms evidence_of_foldFilteredEnumeration_mem
end OddContact
