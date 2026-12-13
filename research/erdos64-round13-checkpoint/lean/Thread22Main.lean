import Thread22Cover
import Thread22Jobs
import Paired22
import LiftTiling
import TwentyTwoWheel

/-!
# Girth 22 under an independent matching action

When a 22-cycle avoids the matching, the nonmatching edges partition
the graph into 22-cycles. When all 22-cycles alternate, the alternating
ring argument applies. In every other case the list of marked words is
exhaustive, and the checked periodic choices give a strict descent.
-/
open SimpleGraph
namespace TwentyTwo.Thread
open Ports Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem independent_power (A : Action G M) (I : Independent G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (c : (cycleGraph 22).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases alt : Zig.Alternates G M
  · exact A.alternating alt odd (goodCopy c)
  by_cases hit : Hits G M
  · by_contra no
    let S : Setting G M := ⟨A,I,fun h => no ⟨5,by decide,h⟩⟩
    obtain ⟨w,mem,live⟩ := covers S hit alt
    exact exclusion S odd no rating jobs all_passed covers_jobs all_lower
      (fun _ => canonical_live S hit) w mem live
  unfold Hits at hit
  push Not at hit
  obtain ⟨a,ha,free⟩ := hit
  have away : Framed.Away M a := free
  obtain ⟨J,fi,p,cover⟩ := Framed.Away.tiling A ha away
  exact Wheel22.partition22 (c 0) (fun v => (A.hd v).ge) p cover A.hg odd

end TwentyTwo.Thread
#print axioms TwentyTwo.Thread.independent_power
