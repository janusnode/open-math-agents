import K4CoveredTransition
namespace ThetaThreeCore
open SimpleGraph

/-- Literal graph-statement audit. No oracle, certificate, pre-proved closure,
induced-copy, freshness, transitivity, or no-theta3 premise is inserted. -/
example (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v = 3) (bipartite : G.IsBipartite)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no10 : ¬ cycleGraph 10 ⊑ G)
    (no16 : ¬ cycleGraph 16 ⊑ G)
    (turns : ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (no5 : ¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5) ∧
      (∀ i : Fin 12, i.val ≤ 5 → A i=B i))
    (f : k4Graph.Copy G) :
    cycleGraph 32 ⊑ G ∨ ∃ branch hit : Bool,
      Nonempty ((k4NextGraph branch hit).Copy G) :=
  k4_covered_four_transition ⟨degree,bipartite,no4,no6,no8,no10,no16⟩ no5 turns f

#print axioms k4_covered_four_transition
#print axioms resolve_model_transition
end ThetaThreeCore
