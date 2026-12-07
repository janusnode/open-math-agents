import ExpectedTypes
import FullTurnPureThetaTwo

/-! PREPARED audit. This module is not credited until strict compilation
against the accepted full22-stage assembly produces its own receipt. -/
namespace FullTurnFinalAudit
open SimpleGraph

/-- Application to a literal expanded graph type checks that the final
proof has no hidden certificate, oracle, rank, enumeration or stage premise. -/
theorem expanded_coverage_graph_statement :
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) → G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) →
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    cycleGraph 32 ⊑ G := FullTurnCertificate.pure_theta_two_coverage_statement

/-- The stronger local redundancy interface remains universe-polymorphic.
Coverage and all three clean-theta alternatives are expanded literally. -/
theorem expanded_polymorphic_redundancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (hcover : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) ∨
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) ∨ cycleGraph 32 ⊑ G :=
  FullTurnCertificate.theta_two_redundancy hdeg hmin hbip h16 hcover htheta

/-- The VT route discharges full coverage inside the final theorem.
No independent coverage or stage certificate hypothesis remains here. -/
theorem expanded_vertex_transitive_redundancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) ∨
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) ∨ cycleGraph 32 ⊑ G :=
  FullTurnCertificate.vertex_transitive_theta_two_redundancy hdeg hvt hmin hbip h16 htheta

set_option pp.universes true in
#check expanded_polymorphic_redundancy
set_option pp.explicit true in
#check expanded_coverage_graph_statement
#print axioms expanded_coverage_graph_statement
#print axioms expanded_polymorphic_redundancy
#print axioms expanded_vertex_transitive_redundancy
end FullTurnFinalAudit
