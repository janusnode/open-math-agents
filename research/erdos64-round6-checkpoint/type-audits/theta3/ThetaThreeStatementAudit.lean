import ThetaThreePublic
open SimpleGraph
open Fin.NatCast

/-! Exact public-statement audit with all three auxiliary predicates expanded. -/
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (htheta : ∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → a i=b i))
    (hbad : ∃ v : V, ¬∀ x y, G.Adj v x → G.Adj v y → x≠y →
      ∃ c : (cycleGraph 12).Copy G, v∈Set.range c ∧ x∈Set.range c ∧ y∈Set.range c) :
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  exact ThetaThreeUncovered.theta_three_missing_forces_five_or_cycle32_forbidden
    G hdeg hvt hbip h4 h6 h8 h10 htriple htheta hbad

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (htheta : ∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → a i=b i)) :
    (∀ v : V, ∀ x y, G.Adj v x → G.Adj v y → x≠y →
      ∃ c : (cycleGraph 12).Copy G, v∈Set.range c ∧ x∈Set.range c ∧ y∈Set.range c) ∨
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  exact ThetaThreeUncovered.theta_three_triple_forces_full_turns_or_five_or_cycle32
    G hdeg hvt hbip h4 h6 h8 h10 htriple htheta

#print axioms ThetaThreeUncovered.cycle32_of_hasMate_triple_no_five
#print axioms ThetaThreeUncovered.theta_three_missing_forces_five_or_cycle32
#print axioms ThetaThreeUncovered.theta_three_missing_forces_five_or_cycle32_forbidden
#print axioms ThetaThreeUncovered.theta_three_triple_forces_full_turns_or_five_or_cycle32
