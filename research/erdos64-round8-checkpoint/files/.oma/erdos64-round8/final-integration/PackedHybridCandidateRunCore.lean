import FullTurnHybridRefinement
import FastCompatible
namespace FullTurnCertificate
open SimpleGraph Function

def unpackJobIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackJobIds count bits (word.shiftRight bits)

def runHybridFold {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :=
  foldFastCompatible leaf prune S m faces input

theorem runHybridFold_eq {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :
    runHybridFold leaf prune S m faces input=foldEnumeration leaf prune S m faces input :=
  foldFastCompatible_eq leaf prune S m faces input

def packedAssignment {n : ℕ} (word : ℕ) (i : Fin 12) : Option (Fin n) :=
  let digit := word / 64^i.val % 64
  if h : digit < n then some ⟨digit,h⟩ else none

theorem supportPlan_supportAfter {n : ℕ} {S : Finset (Fin n)}
    {faces : List (RefinementFace n)} (h : SupportPlanValid S faces) :
    supportAfter S (faces.map RefinementFace.face)=Finset.univ := by
  induction faces generalizing S with
  | nil => exact h
  | cons F faces ih =>
    obtain ⟨hT,hS,hrest⟩ := h
    simpa only [List.map_cons,supportAfter,←hT,←hS] using ih hrest

theorem refinementEvidence_of_foldEnumeration {n : ℕ}
    (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n)
    (input rest : List ℕ)
    (checked : foldEnumeration leaf prune S tree.assignment
      (faces.map RefinementFace.face) input=some rest) :
    RefinementEvidence edges targets prune S faces tree := by
  intro contact hprune hinj hpatterns hvalid hm
  have hi : ∀ A∈faces.map RefinementFace.face, Injective A := by
    intro A hA
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hA
    exact hinj F hF
  have hp : ∀ A∈faces.map RefinementFace.face, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
    intro A hA
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hA
    exact hpatterns F hF
  have hmem := enumerateContacts_complete contact prune hprune
    (faces.map RefinementFace.face) hi hp S tree.assignment hm (supportPlan_supportAfter hvalid)
  have hf : foldStates leaf
      (enumerateStates prune S tree.assignment (faces.map RefinementFace.face)) input=some rest := by
    rw [foldEnumeration_eq]
    exact checked
  exact evidence_of_foldStates_mem hleaf hf hmem

theorem refinementEvidence_append {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)}
    {xs ys : List (AssignmentTree n)}
    (hx : ∀tree∈xs, RefinementEvidence edges targets prune S faces tree)
    (hy : ∀tree∈ys, RefinementEvidence edges targets prune S faces tree) :
    ∀tree∈xs++ys, RefinementEvidence edges targets prune S faces tree := by
  intro tree ht
  rcases List.mem_append.mp ht with h | h
  · exact hx tree h
  · exact hy tree h

theorem refinementEvidence_singleton {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} {tree : AssignmentTree n}
    (h : RefinementEvidence edges targets prune S faces tree) :
    ∀child∈[tree], RefinementEvidence edges targets prune S faces child := by
  intro child hc
  have : child=tree := List.mem_singleton.mp hc
  simpa only [this] using h

def decodedOverlapPattern (code : ℕ) : OverlapPattern :=
  if code=0 then none else
    let q := code-1
    some (⟨q/72%12,Nat.mod_lt _ (by decide)⟩,
      ⟨q/6%12,Nat.mod_lt _ (by decide)⟩,q/3%2==1,⟨q%3,Nat.mod_lt _ (by decide)⟩)

structure HybridStage (n : ℕ) where
  edges : List (ℕ×ℕ)
  targets : List NextTarget
  leaf : PartialState (Fin n) → List ℕ → Option (List ℕ)
  leaf_sound : ∀state input rest,leaf state input=some rest →
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
  prune : PartialState (Fin n) → Bool
  bits : ℕ
  fold : Finset (Fin n) → (Fin 12 → Option (Fin n)) → List (Fin 12 → Fin n) → List ℕ → Option (List ℕ)
  fold_eq : ∀S m faces input,fold S m faces input=foldEnumeration leaf prune S m faces input

structure PatternContext (n : ℕ) where
  stage : HybridStage n
  support : Finset (Fin n)
  face : RefinementFace n
  faces : List (RefinementFace n)
  assignment : Fin 12 → Option (Fin n)

def PatternContext.tree {n : ℕ} (ctx : PatternContext n) (job : ℕ) : AssignmentTree n :=
  .node (mergeAssignment ctx.assignment
    (patternAssignment ctx.face.face (decodedOverlapPattern (job%1024)))) []

def PatternContext.check {n : ℕ} (ctx : PatternContext n) (jobs : List ℕ) : Bool :=
  jobs.all fun job => decide (ctx.stage.fold
    ctx.face.nextSupport (ctx.tree job).assignment (ctx.faces.map RefinementFace.face)
    (unpackJobIds (job/1024%64) ctx.stage.bits (job/65536))=some [])

theorem PatternContext.evidence {n : ℕ} {ctx : PatternContext n} {jobs : List ℕ}
    (checked : ctx.check jobs=true) :
    ∀tree∈jobs.map ctx.tree, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree := by
  intro tree ht
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp ht
  exact refinementEvidence_of_foldEnumeration ctx.stage.edges ctx.stage.targets ctx.stage.leaf ctx.stage.leaf_sound
    ctx.stage.prune ctx.face.nextSupport ctx.faces (ctx.tree job)
    (unpackJobIds (job/1024%64) ctx.stage.bits (job/65536)) []
    (by simpa only [ctx.stage.fold_eq] using
      of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))

def PatternContext.runTrees {n k : ℕ} (ctx : PatternContext n)
    (jobs : Fin k → List ℕ) : List (AssignmentTree n) :=
  (List.finRange k).flatMap (fun i => (jobs i).map ctx.tree)

theorem PatternContext.runEvidence {n k : ℕ} (ctx : PatternContext n)
    {jobs : Fin k → List ℕ} (checked : ∀i,ctx.check (jobs i)=true) :
    ∀tree∈ctx.runTrees jobs, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree := by
  intro tree ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact PatternContext.evidence (checked i) tree hi

theorem refinementEvidence_nil {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} :
    ∀tree∈([] : List (AssignmentTree n)), RefinementEvidence edges targets prune S faces tree := by
  intro tree h
  simp at h

def PatternContext.node {n : ℕ} (ctx : PatternContext n)
    (children : List (AssignmentTree n)) : AssignmentTree n := .node ctx.assignment children

def PatternContext.c {n : ℕ} (ctx : PatternContext n) (children : List (AssignmentTree n)) : Bool :=
  checkRefinementChildren ctx.stage.prune ctx.support ctx.assignment ctx.face
    (candidatePatterns ctx.face.face ctx.assignment) children

def PatternContext.E {n : ℕ} (ctx : PatternContext n) (tree : AssignmentTree n) : Prop :=
  RefinementEvidence ctx.stage.edges ctx.stage.targets ctx.stage.prune ctx.support
    (ctx.face::ctx.faces) tree

theorem PatternContext.step {n : ℕ} {ctx : PatternContext n} {children : List (AssignmentTree n)}
    (hnode : ctx.c children=true)
    (hchildren : ∀tree∈children, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree) : ctx.E (ctx.node children) :=
  refinementEvidence_node _ _ _ _ ctx.face ctx.faces (ctx.node children) hnode hchildren

#print axioms supportPlan_supportAfter
#print axioms refinementEvidence_of_foldEnumeration
#print axioms refinementEvidence_append
#print axioms PatternContext.evidence
#print axioms PatternContext.step
#print axioms PatternContext.runEvidence
end FullTurnCertificate
