import Nested22
import DuoFinish22
import TriFinish22
/-!
# Two-edge transitivity with more than one shortest completion
-/
open SimpleGraph
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Duo.cases (T : Duo G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (hb : G.IsBipartite) (n : ¬Unique2 G) (C : Double.Spectrum) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have result (e : cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    rcases e with h|h|h
    · exact ⟨5,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨7,by decide,h⟩
  by_cases t : Tri G
  · by_cases q : Tetra G
    · exact result (q.nonunique hd hg hb n)
    by_cases u : Unique4 G
    · rcases t.uniqueFour hd hg hb q u with h|h
      · exact ⟨5,by decide,h⟩
      · exact ⟨7,by decide,h⟩
    exact t.multiple hd hg (Scope.odd_free hb) q u
  exact result (T.fromSpectrum hd hg hb t C)
end TwentyTwo
#print axioms TwentyTwo.Duo.cases
