import MissingClosurePublicCompact

open SimpleGraph

/- Exact stronger graph statement used as the proposed missing-case child. -/
theorem R9MissingCaseAudit :
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) → cycleGraph 32 ⊑ G := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing
  exact (MissingSeedClosure.missing_forces_16_or_32 G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing).resolve_left h16

#print axioms R9MissingCaseAudit
set_option pp.all true in
#check @R9MissingCaseAudit
