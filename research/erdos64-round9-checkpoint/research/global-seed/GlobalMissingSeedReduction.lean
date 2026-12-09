import InitialThetaFiveCopy

/- Source: janusnode round6 and round9 checked sources. This composition
uses the existing missing-turn normalization and the new three-seed theorem.
It does not assert that any of the three seed graphs has been closed. -/
namespace R9MissingSeed
open SimpleGraph InitialThetaFiveGeometry ThetaFiveMissing.InitialPatches

theorem missing_cycle32_or_three_seeds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : OriginalTriple G) (hmissing : MissingCoverage G) :
    cycleGraph 32 ⊑ G ∨ Nonempty (Prefix12.graph.Copy G) ∨
      Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) := by
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
      htriple hmissing with htheta | hcycle
  · exact Or.inr (initial_three_seed_copies G hdeg hvt hmin hmissing htheta htriple)
  · exact Or.inl hcycle

theorem raw_missing_cycle32_or_three_seeds {V : Type*} [Fintype V]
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
    cycleGraph 32 ⊑ G ∨ Nonempty (Prefix12.graph.Copy G) ∨
      Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  missing_cycle32_or_three_seeds G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing

#print axioms missing_cycle32_or_three_seeds
#print axioms raw_missing_cycle32_or_three_seeds
end R9MissingSeed
