import ArcConclusion22
import TurnEnd
/-!
# The arc-transitive branch at girth 22

First ask whether two successive edges on a shortest cycle determine
that cycle. If uniqueness fails, split according to the action on
oriented pairs that occur in shortest cycles.
-/
open SimpleGraph
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem arc_power (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (hb : G.IsBipartite) (a : (cycleGraph 22).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases u : Unique2 G
  · exact Single.unique_power T hd hg (Scope.odd_free hb) ⟨a⟩ u
  by_cases d : Duo G
  · exact d.nonunique hd hg hb u
  exact Single.turns T hd hg hb a d
end TwentyTwo
#print axioms TwentyTwo.arc_power
