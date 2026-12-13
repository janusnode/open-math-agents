import TwentyWheel
import LiftTiling
import MatchGaps

/-!
# Applying the partition theorem

A single 20-cycle missing the invariant matching supplies a spanning
partition by translating it through all vertices. The same partition
theorem handles the uniformly labelled and framed reductions.
-/
open SimpleGraph
namespace Twenty
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Labels.Tiling.dyadic (P : Labels.Tiling G) (x : V)
    (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨I,_,f,part⟩ := P
  exact Wheel20.partition20 x (fun v => (hd v).ge) f part hg odd

theorem Ports.Action.no_hits {M : V → V} (S : Ports.Action G M)
    (h : ¬ Ports.Run.Hits G M) : Labels.Tiling G := by
  unfold Ports.Run.Hits at h
  push Not at h
  obtain ⟨a,ha,miss⟩ := h
  exact Framed.Away.tiling S ha miss

end Twenty
#print axioms Twenty.Labels.Tiling.dyadic
#print axioms Twenty.Ports.Action.no_hits
