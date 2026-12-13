import G22Conclusion
import G22Check

open SimpleGraph
namespace TwentyTwo.Ports
open Labels
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Labelled.solved (L : Labelled G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (C : (cycleGraph 22).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  L.from_tree hd hg odd C Certificate.check_all
end TwentyTwo.Ports
#print axioms TwentyTwo.Ports.Labelled.solved
