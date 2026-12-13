import PairedCross22
import MatchingCross22
import ZigMain

open SimpleGraph
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {a : Ring V} {M : V → V}

theorem Ports.Action.alternating (S : Ports.Action G M) (alt : Zig.Alternates G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (g : Good G a) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  Zig.alternating S.hg S.inv S.cross alt odd g

theorem Zig.independent_alternating (S : Ports.Action G M) (_T : Ports.Independent G M)
    (alt : Zig.Alternates G M) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (g : Good G a) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := S.alternating alt odd g

namespace Labels
theorem Face.paired {f : Letter → V → V} {l : Line} (A : Face G true f a l)
    (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (alt : Zig.Alternates G (f 0)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  Zig.alternating hg (A.U.inv 0) (A.U.cross hd alt) alt odd A.good
end Labels
end TwentyTwo
#print axioms TwentyTwo.Ports.Action.alternating
#print axioms TwentyTwo.Labels.Face.paired
