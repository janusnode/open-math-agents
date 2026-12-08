import GenericPooledFold
import FullTurnHybridRefinement

namespace FullTurnCertificate
open SimpleGraph Function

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

theorem refinementEvidence_of_pooledEnumeration {n : ℕ}
    (edges : List (ℕ×ℕ)) (targets : List NextTarget) (pool : List (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n)
    (input rest : List ℕ)
    (checked : foldEnumeration (pooledFoldLeaf pool targets edges) prune S tree.assignment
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
  have hf : foldStates (pooledFoldLeaf pool targets edges)
      (enumerateStates prune S tree.assignment (faces.map RefinementFace.face)) input=some rest := by
    rw [foldEnumeration_eq]
    exact checked
  exact evidence_of_foldStates_mem (fun _ _ _ h => pooledFoldLeaf_sound h) hf hmem

structure PooledRefinementJob (n : ℕ) where
  support : Finset (Fin n)
  faces : List (RefinementFace n)
  assignmentWord : ℕ
  input : List ℕ

def PooledRefinementJob.tree {n : ℕ} (job : PooledRefinementJob n) : AssignmentTree n :=
  .node (packedAssignment job.assignmentWord) []

def checkPooledRefinementJobs {n : ℕ} (edges : List (ℕ×ℕ))
    (targets : List NextTarget) (pool : List (List ℕ))
    (prune : PartialState (Fin n) → Bool) (jobs : List (PooledRefinementJob n)) : Bool :=
  jobs.all fun job => decide (foldEnumeration (pooledFoldLeaf pool targets edges) prune
    job.support job.tree.assignment (job.faces.map RefinementFace.face) job.input=some [])

theorem pooledRefinementJob_evidence {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {pool : List (List ℕ)}
    {prune : PartialState (Fin n) → Bool} {jobs : List (PooledRefinementJob n)}
    (checked : checkPooledRefinementJobs edges targets pool prune jobs=true)
    {job : PooledRefinementJob n} (hmem : job∈jobs) :
    RefinementEvidence edges targets prune job.support job.faces job.tree :=
  refinementEvidence_of_pooledEnumeration edges targets pool prune job.support job.faces
    job.tree job.input [] (of_decide_eq_true ((List.all_eq_true.mp checked) job hmem))

def packedJobTree {n : ℕ} (job : ℕ×List ℕ) : AssignmentTree n :=
  .node (packedAssignment job.1) []

def checkPackedJobs {n : ℕ} (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (pool : List (List ℕ)) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (faces : List (RefinementFace n)) (jobs : List (ℕ×List ℕ)) : Bool :=
  jobs.all fun job => decide (foldEnumeration (pooledFoldLeaf pool targets edges) prune
    S (packedAssignment job.1) (faces.map RefinementFace.face) job.2=some [])

theorem packedJobs_evidence {n : ℕ} {edges : List (ℕ×ℕ)} {targets : List NextTarget}
    {pool : List (List ℕ)} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} {jobs : List (ℕ×List ℕ)}
    (checked : checkPackedJobs edges targets pool prune S faces jobs=true) :
    ∀ tree∈jobs.map (packedJobTree (n:=n)), RefinementEvidence edges targets prune S faces tree := by
  intro tree ht
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp ht
  exact refinementEvidence_of_pooledEnumeration edges targets pool prune S faces
    (packedJobTree job) job.2 [] (of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))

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

def patternJobTree {n : ℕ} (m : Fin 12 → Option (Fin n)) (A : Fin 12 → Fin n)
    (job : ℕ×List ℕ) : AssignmentTree n :=
  .node (mergeAssignment m (patternAssignment A (decodedOverlapPattern job.1))) []

def checkPatternJobs {n : ℕ} (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (pool : List (List ℕ)) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (faces : List (RefinementFace n))
    (m : Fin 12 → Option (Fin n)) (A : Fin 12 → Fin n) (jobs : List (ℕ×List ℕ)) : Bool :=
  jobs.all fun job => decide (foldEnumeration (pooledFoldLeaf pool targets edges) prune
    S (patternJobTree m A job).assignment (faces.map RefinementFace.face) job.2=some [])

theorem patternJobs_evidence {n : ℕ} {edges : List (ℕ×ℕ)} {targets : List NextTarget}
    {pool : List (List ℕ)} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)}
    {m : Fin 12 → Option (Fin n)} {A : Fin 12 → Fin n} {jobs : List (ℕ×List ℕ)}
    (checked : checkPatternJobs edges targets pool prune S faces m A jobs=true) :
    ∀tree∈jobs.map (patternJobTree m A), RefinementEvidence edges targets prune S faces tree := by
  intro tree ht
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp ht
  exact refinementEvidence_of_pooledEnumeration edges targets pool prune S faces
    (patternJobTree m A job) job.2 [] (of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))

#print axioms supportPlan_supportAfter
#print axioms refinementEvidence_of_pooledEnumeration
#print axioms pooledRefinementJob_evidence
#print axioms packedJobs_evidence
#print axioms refinementEvidence_append
#print axioms refinementEvidence_singleton
#print axioms patternJobs_evidence
end FullTurnCertificate
