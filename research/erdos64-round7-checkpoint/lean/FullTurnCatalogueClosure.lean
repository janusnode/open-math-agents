import FullTurnCertificateConsumer

/-! Bottom-up closure of a finite catalogue. Every transition must point to
a strictly later index. No graph isomorphism or concrete certificate is
assumed, and each local exclusion remains an explicit premise. -/

namespace FullTurnCertificate
open SimpleGraph

theorem no_finite_ascending_predicate {n : ℕ} (P : Fin n → Prop)
    (step : ∀ i, P i → ∃ j, i.val<j.val ∧ P j) : ∀ i, ¬ P i := by
  have aux : ∀ k : ℕ, ∀ i : Fin n, n-i.val=k → ¬ P i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi hPi
      obtain ⟨j,hij,hPj⟩ := step i hPi
      have hjk : n-j.val<k := by have := j.isLt; omega
      exact ih (n-j.val) hjk j rfl hPj
  intro i
  exact aux (n-i.val) i rfl

private theorem mem_of_index {α : Type*} {l : List α} {index : ℕ} {a : α}
    (h : l[index]?=some a) : a∈l := by
  induction l generalizing index with
  | nil => simp at h
  | cons b l ih =>
    cases index with
    | zero =>
      have hb : b=a := by simpa using h
      subst a
      exact List.mem_cons_self
    | succ index =>
      exact List.mem_cons_of_mem b (ih h)

theorem catalogue_targets_closed {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (catalogue : Fin n → NextTarget)
    (closed : ∀ i, ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G)
    (indices : List (Fin n)) : ClosesTargets G (indices.map catalogue) := by
  intro index target htarget
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (mem_of_index htarget)
  subst target
  exact closed i

/-- Local graph transitions plus strict catalogue-index ascent exclude
every catalogue patch. All concrete transitions are explicit inputs. -/
theorem catalogue_excluded_of_transitions {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (catalogue : Fin n → NextTarget)
    (step : ∀ i, (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G →
      ∃ j, i.val<j.val ∧ (natEdgeGraph (catalogue j).vertexCount (catalogue j).edges) ⊑ G) :
    ∀ i, ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G :=
  no_finite_ascending_predicate _ step

/-- A finite DAG can also be closed directly from local certificate
exclusion lemmas whose only unresolved premises are later targets. -/
theorem catalogue_excluded_of_local_closures {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (catalogue : Fin n → NextTarget) (nextIndices : Fin n → List (Fin n))
    (ascending : ∀ i j, j∈nextIndices i → i.val<j.val)
    (localClose : ∀ i, ClosesTargets G ((nextIndices i).map catalogue) →
      ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G) :
    ∀ i, ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G := by
  have aux : ∀ k : ℕ, ∀ i : Fin n, n-i.val=k →
      ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      apply localClose i
      intro index target htarget
      obtain ⟨j,hj,he⟩ := List.mem_map.mp (mem_of_index htarget)
      subst target
      have hij := ascending i j hj
      have hjk : n-j.val<k := by have := j.isLt; omega
      exact ih (n-j.val) hjk j rfl
  intro i
  exact aux (n-i.val) i rfl

#print axioms no_finite_ascending_predicate
#print axioms catalogue_excluded_of_local_closures
end FullTurnCertificate
