import SeedClosureCommon
import ThetaFiveMissingMatching
/-! Raw graph context without importing the initial-seed classification. -/
namespace MissingSeedClosure
open SimpleGraph

theorem context_of_counterexample {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G) (h32 : ¬cycleGraph 32 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) : Context G := by
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  have htheta : DodecagonTheta.CleanTheta G 5 := by
    rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
        htriple hmissing with h | h
    · exact h
    · exact False.elim (h32 h)
  exact {
    avoid := {
      degree := fun v => (hdeg v).le
      girth := hmin
      bipartite := hbip
      no16 := h16
      no32 := h32 }
    matching := ThetaFiveMissingMatching.hasMate_of_theta_five_missing
      G hdeg hvt hmin hmissing htheta
    degree := hdeg
    transitive := hvt
    missing := hmissing }

#print axioms context_of_counterexample
end MissingSeedClosure
