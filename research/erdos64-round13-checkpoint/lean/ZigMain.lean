import ZigRange
import ZigShort

/-!
# Alternating 22-cycles under a local crossing condition

Assume that every shortest cycle alternates with a matching and admits
an exterior face at each matching edge. Choose successive
faces by alternating the two nearest matching edges. The shortest
contact closes an induced ring. Its private arcs and contact edges
can be assembled into a power-of-two cycle, or else they contradict
girth or the alternation hypothesis.
-/
open SimpleGraph
namespace TwentyTwo.Zig
open Ports
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {M : V → V} {a : Ring V}

theorem alternating (hg : Girth G) (inv : ∀ v, M (M v)=v) (T : Crosses G M)
    (alt : Alternates G M) (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (g : Good G a) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let S : Rules G M := ⟨hg,inv,T,alt,odd⟩
  have start : ∃ c, Face G M c := by
    by_cases e : a 1=M (a 0)
    · exact ⟨a,g,e⟩
    exact ⟨shift a,g.shift,of_not_not (fun h => e ((alt a g 0).mpr h))⟩
  obtain ⟨c,hc⟩ := start
  obtain ⟨L,f,H⟩ := necklace_exists S hc
  have use : ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
    rcases le_or_gt 20 L.m with h|h
    · exact long L h
    · exact short L (by omega)
  obtain ⟨D,hD⟩ := use
  exact H.result D S hD

end TwentyTwo.Zig
