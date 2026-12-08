import FullTurnCatalogueClosure
namespace FullTurnCertificate
open SimpleGraph
lemma closure_of_local_transition {V : Type*} {G : SimpleGraph V}
    (n : ℕ) (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (transition : ∀ _f : (natEdgeGraph n edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
        (natEdgeGraph target.vertexCount target.edges) ⊑ G)
    (closed : ClosesTargets G targets) : ¬ (natEdgeGraph n edges) ⊑ G := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := transition f
  exact closed index target ht hcopy
end FullTurnCertificate
