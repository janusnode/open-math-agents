import ThetaTwoPublic
open SimpleGraph

example {V : Type*} [Fintype V] {G : SimpleGraph V}
    (transitive : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (forward : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
    ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C :=
  ThetaTwoCoverage.incidence_reverse transitive forward

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x=y)
    (girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (theta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y :=
  ThetaTwoCoverage.all_two_paths_of_clean_theta_two G degree transitive girth theta

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x=y)
    (girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (theta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    ∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D :=
  ThetaTwoCoverage.four_supports_of_clean_theta_two G degree transitive girth theta

#print axioms ThetaSixNoFourth.copy_adj_iff
#print axioms ThetaTwoCoverage.copiesAt_card_eq
#print axioms ThetaTwoCoverage.incidence_reverse
#print axioms ThetaTwoCoverage.turnSupport_map
#print axioms ThetaTwoCoverage.neighborFinset_of_three
#print axioms ThetaTwoCoverage.common_neighbor_of_missing_turn
#print axioms ThetaTwoCoverage.align_two_path
#print axioms ThetaTwoCoverage.turnSupport_of_clean_theta_two
#print axioms ThetaTwoCoverage.all_two_paths_of_clean_theta_two
#print axioms ThetaTwoCoverage.four_supports_of_clean_theta_two
