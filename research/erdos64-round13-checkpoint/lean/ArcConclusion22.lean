import ArcCases22
import DuoSpectrum22
open SimpleGraph
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Two-edge transitivity and at least one repeated two-edge path suffice. -/
theorem Duo.nonunique (T : Duo G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (hb : G.IsBipartite) (n : ¬Unique2 G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  T.cases hd hg hb n Double.spectrum
end TwentyTwo
#print axioms TwentyTwo.Duo.nonunique
