import MissingSeedClosureCompact
import InitialThetaFiveCopy
import ThetaFiveMissingMatching

/- Reuses Janus round6 normalization, round9 initial geometry, and all checked
native face-enumeration row certificates. This module exposes every ambient
assumption; no transition, phase, matching, or forbidden-target callback occurs
in the final statement. -/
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

theorem raw_initial_seeds_no_copies {V : Type*} [Fintype V]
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
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) :
    ¬Nonempty (ThetaFiveMissing.InitialPatches.Prefix12.graph.Copy G) ∧
    ¬Nonempty (ThetaFiveMissing.InitialPatches.Prefix14.graph.Copy G) ∧
    ¬Nonempty (ThetaFiveMissing.InitialPatches.Prefix32.graph.Copy G) :=
  initial_seeds_no_copies
    (context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing)

theorem missing_forces_16_or_32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact Or.inl h16
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inr h32
  have ctx := context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  have htheta : DodecagonTheta.CleanTheta G 5 := by
    rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
        htriple hmissing with h | h
    · exact h
    · exact False.elim (h32 h)
  obtain ⟨hA,hB,hC⟩ := initial_seeds_no_copies ctx
  rcases InitialThetaFiveGeometry.initial_three_seed_copies G hdeg hvt hmin hmissing htheta htriple with h | h | h
  · exact False.elim (hA h)
  · exact False.elim (hB h)
  · exact False.elim (hC h)

#print axioms context_of_counterexample
#print axioms raw_initial_seeds_no_copies
#print axioms missing_forces_16_or_32
set_option pp.all true in
#check @missing_forces_16_or_32
end MissingSeedClosure
