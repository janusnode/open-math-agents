import OldOrFresh
import OddLeafEvidence

namespace OldOrFresh
open SimpleGraph OddContact

theorem no_copy_of_old_and_fresh_closed {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (root p q : Fin n)
    (hp : (natEdgeGraph n es).Adj root p) (hq : (natEdgeGraph n es).Adj root q) (hpq : p ≠ q)
    (hold : ∀ c : Fin n, c ≠ root → c ≠ p → c ≠ q →
      ¬Nonempty ((natEdgeGraph n (es++[(root.val,c.val)])).Copy G))
    (hfresh : ¬Nonempty ((natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G)) :
    ¬Nonempty ((natEdgeGraph n es).Copy G) := by
  rintro ⟨f⟩
  rcases old_or_fresh_extension hdeg es hb f root p q hp hq hpq with ⟨c,hc,hcp,hcq,hcopy⟩ | hcopy
  · exact hold c hc hcp hcq hcopy
  · exact hfresh hcopy

def NoTargetCopy {V : Type*} (G : SimpleGraph V) (t : NextTarget) : Prop :=
  ¬Nonempty ((natEdgeGraph t.vertexCount t.edges).Copy G)

theorem no_copy_of_target_transition {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (targets : List NextTarget)
    (transition : ∀ _f : (natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), targets[index]? = some target ∧
        Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G))
    (closed : ∀ (index : ℕ) (target : NextTarget), targets[index]? = some target → NoTargetCopy G target) :
    NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := transition f
  exact closed index target ht hcopy

/-- A finite concrete DAG can assign decreasing ranks. Every edge callback
must be proved by concrete row theorems; no closure premise is hidden. -/
theorem no_copies_of_ranked_transitions {ι V : Type*} {G : SimpleGraph V}
    (models : ι → NextTarget) (rank : ι → ℕ)
    (step : ∀ i, ∀ _f : (natEdgeGraph (models i).vertexCount (models i).edges).Copy G,
      ∃ j, rank j < rank i ∧ Nonempty ((natEdgeGraph (models j).vertexCount (models j).edges).Copy G)) :
    ∀ i, NoTargetCopy G (models i) := by
  have h : ∀ r, ∀ i, rank i = r → NoTargetCopy G (models i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hi hf
      obtain ⟨f⟩ := hf
      obtain ⟨j,hj,hcopy⟩ := step i f
      exact ih (rank j) (by omega) j rfl hcopy
  exact fun i => h (rank i) i rfl

#print axioms no_copy_of_old_and_fresh_closed
#print axioms no_copy_of_target_transition
#print axioms no_copies_of_ranked_transitions
end OldOrFresh
