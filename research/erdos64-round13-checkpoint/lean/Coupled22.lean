import LiftCheck
import FrameSheets
import Thread22Main
/-!
# Both actions on the two ends of a matching edge

The frame calculation is needed precisely when the stabilizer cannot
exchange the two choices at one end while fixing the choices at the
other end.
-/
open SimpleGraph
namespace TwentyTwo.Framed
open Ports
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {M : V → V}

theorem coupled_power (S : Action G M) (C : Coupled G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (a : (cycleGraph 22).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  coupled_reduction S C odd a Trim.check_all sheets

theorem matching_power (S : Action G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (a : (cycleGraph 22).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h : Coupled G M
  · exact coupled_power S h odd a
  exact Thread.independent_power S (S.independent h) odd a

end TwentyTwo.Framed
#print axioms TwentyTwo.Framed.coupled_power
#print axioms TwentyTwo.Framed.matching_power
