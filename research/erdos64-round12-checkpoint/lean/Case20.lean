import G20Split
import Labelled20
import Coupled20
import TwinFinish
import MatchReduction
import TwentyTiling
/-!
# All cases except directed-edge transitivity
-/
open SimpleGraph
namespace Twenty
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem matching_dyadic {M : V → V} (S : Ports.Action G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 20).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra bad
  have no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G := fun k e h => bad ⟨k,e,h⟩
  have dispose (P : Labels.Tiling G) : False := by
    obtain ⟨k,h,h'⟩ := P.dyadic (C 0) S.hd S.hg odd
    exact no k h h'
  by_cases co : Ports.Coupled G M
  · exact dispose (Framed.Check.coupled S co C odd no)
  have I := S.independent co
  by_cases H : Ports.Run.Hits G M
  · have a : Twin.Alternates G M :=
      Ports.Run.alternating ⟨S,I,no 5 (by decide)⟩ H (no 6 (by decide))
    rcases Twin.independent_alternating S I a odd (goodCopy C) with h|h|h
    · exact no 5 (by decide) h
    · exact no 6 (by decide) h
    · exact no 7 (by decide) h
  · exact dispose (S.no_hits H)

theorem remaining_arc (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 20).Copy G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G) : Ports.ArcTrans G := by
  rcases Ports.cases hd ht hg (C 0) with L|⟨M,S⟩|a
  · obtain ⟨k,h,h'⟩ := (Labels.Garland.rigid L hd hg odd C no).dyadic (C 0) hd hg odd
    exact (no k h h').elim
  · obtain ⟨k,h,h'⟩ := matching_dyadic S odd C
    exact (no k h h').elim
  · exact a

end Twenty
#print axioms Twenty.remaining_arc
