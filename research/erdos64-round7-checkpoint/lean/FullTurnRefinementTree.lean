import FullTurnFoldChecker

/-! Ordered complete branch refinement with literal partial assignments. Each
candidate is independently rejected by compatibility/pruning or consumes one
extensionally equal child. Extra or missing children fail. Literal support
caches require exact equalities and the final support must be all old labels. -/
namespace FullTurnCertificate
open SimpleGraph

inductive AssignmentTree (n : ℕ) where
  | node (assignment : Fin 12 → Option (Fin n)) (children : List (AssignmentTree n))

def AssignmentTree.assignment {n : ℕ} : AssignmentTree n → Fin 12 → Option (Fin n)
  | .node m _ => m

def AssignmentTree.children {n : ℕ} : AssignmentTree n → List (AssignmentTree n)
  | .node _ children => children

structure RefinementFace (n : ℕ) where
  support : Finset (Fin n)
  nextSupport : Finset (Fin n)
  face : Fin 12 → Fin n

def SupportPlanValid {n : ℕ} (S : Finset (Fin n)) : List (RefinementFace n) → Prop
  | [] => S=Finset.univ
  | F::rest => F.support=cycleSupport F.face ∧
      F.nextSupport=S∪F.support ∧ SupportPlanValid F.nextSupport rest

def assignmentEqBool {n : ℕ} (m a : Fin 12 → Option (Fin n)) : Bool :=
  (List.finRange 12).all (fun i => decide (m i=a i))

theorem assignmentEqBool_sound {n : ℕ} {m a : Fin 12 → Option (Fin n)}
    (h : assignmentEqBool m a=true) : m=a := by
  funext i
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (by simp))

def checkRefinementChildren {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n) :
    List OverlapPattern → List (AssignmentTree n) → Bool
  | [],children => children.isEmpty
  | p::patterns,children =>
      let a := patternAssignment F.face p
      if Compatible S m F.support a then
        let next := mergeAssignment m a
        if prune (F.nextSupport,next) then
          match children with
          | [] => false
          | child::children => assignmentEqBool next child.assignment &&
              checkRefinementChildren prune S m F patterns children
        else checkRefinementChildren prune S m F patterns children
      else checkRefinementChildren prune S m F patterns children

theorem child_of_checked_refinement {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n)
    {patterns : List OverlapPattern} {children : List (AssignmentTree n)}
    (h : checkRefinementChildren prune S m F patterns children=true)
    {p : OverlapPattern} (hp : p∈patterns)
    (hc : Compatible S m F.support (patternAssignment F.face p))
    (hq : prune (F.nextSupport,mergeAssignment m (patternAssignment F.face p))=true) :
    ∃ child∈children, child.assignment=mergeAssignment m (patternAssignment F.face p) := by
  induction patterns generalizing children with
  | nil => simp at hp
  | cons q patterns ih =>
    by_cases hqc : Compatible S m F.support (patternAssignment F.face q)
    · cases hqp : prune (F.nextSupport,mergeAssignment m (patternAssignment F.face q)) with
      | false =>
        have hh : checkRefinementChildren prune S m F patterns children=true := by
          simpa [checkRefinementChildren,hqc,hqp] using h
        rcases List.mem_cons.mp hp with rfl | hp
        · simp [hqp] at hq
        · exact ih hh hp
      | true =>
        cases children with
        | nil => simp [checkRefinementChildren,hqc,hqp] at h
        | cons child children =>
          have hh : assignmentEqBool (mergeAssignment m (patternAssignment F.face q)) child.assignment=true ∧
              checkRefinementChildren prune S m F patterns children=true := by
            simpa [checkRefinementChildren,hqc,hqp] using h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨child,List.mem_cons_self,(assignmentEqBool_sound hh.1).symm⟩
          · obtain ⟨next,hn,he⟩ := ih hh.2 hp
            exact ⟨next,List.mem_cons_of_mem _ hn,he⟩
    · have hh : checkRefinementChildren prune S m F patterns children=true := by
        simpa [checkRefinementChildren,hqc] using h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hqc hc).elim
      · exact ih hh hp

def checkRefinementTree {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n)) :
    List (RefinementFace n) → AssignmentTree n → α → Option α
  | [],tree,input => if prune (S,tree.assignment) then leaf (S,tree.assignment) input else some input
  | F::rest,tree,input =>
      if checkRefinementChildren prune S tree.assignment F
          (candidatePatterns F.face tree.assignment) tree.children then
        tree.children.foldlM (fun tail child =>
          checkRefinementTree leaf prune F.nextSupport rest child tail) input
      else none

theorem success_of_foldlM_mem {α β : Type*} (f : α → β → Option α)
    {xs : List β} {input rest : α} (h : xs.foldlM f input=some rest)
    {x : β} (hx : x∈xs) : ∃ before after, f before x=some after := by
  induction xs generalizing input with
  | nil => simp at hx
  | cons first xs ih =>
    simp only [List.foldlM_cons] at h
    cases hf : f input first with
    | none => simp [hf] at h
    | some tail =>
      have hs : xs.foldlM f tail=some rest := by simpa [hf] using h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨input,tail,hf⟩
      · exact ih hs hx

#print axioms assignmentEqBool_sound
#print axioms child_of_checked_refinement
#print axioms success_of_foldlM_mem
end FullTurnCertificate
