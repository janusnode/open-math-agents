import G22Coverage

open SimpleGraph
namespace TwentyTwo.Ports
open Labels
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Labelled.from_tree (L : Labelled G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (C : (cycleGraph 22).Copy G)
    (all : ∀ d, Census d) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  L.of_census hd hg odd C all Rows.all
end TwentyTwo.Ports
#print axioms TwentyTwo.Ports.Labelled.from_tree
