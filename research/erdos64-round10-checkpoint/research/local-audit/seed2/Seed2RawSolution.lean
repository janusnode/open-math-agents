import Seed2Closure

namespace StageH4
open SimpleGraph
theorem raw_solution :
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
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    ¬ Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G) := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing h32
  exact no_copy_2 (MissingSeedClosure.context_of_counterexample
    G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing)

#print axioms raw_solution
set_option pp.all true in
#check @raw_solution
end StageH4
