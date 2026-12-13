import DialConclusion
import DialSolvedDart
import DialSolvedPair
import DialSolvedTwist
import DialSolvedTriple
open SimpleGraph
namespace Twenty.Dial

theorem arc_end {V F : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d : Mode} {π : F → V} {R T : Op F} {H : Phase → Op F}
    (hd : ∀ t, G.degree t=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (ex : ∃ c, Good G c) (S : Frame G d π R T H) (onto : Function.Surjective π) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  apply conclusion hd hg odd ex S onto
  cases d
  · exact solvedDart
  · exact solvedPair
  · exact solvedTwist
  · exact solvedTriple

end Twenty.Dial
#print axioms Twenty.Dial.arc_end
