import ThetaTwoInline
open SimpleGraph

example {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x=y)
    (bipartite : G.IsBipartite)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) (ten : ¬ cycleGraph 10 ⊑ G)
    (theta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y) ∧
    (∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D) :=
  ThetaTwoInline.theta_two_rich_data G degree transitive bipartite four six eight ten theta

#print axioms ThetaTwoInline.theta_two_rich_data
