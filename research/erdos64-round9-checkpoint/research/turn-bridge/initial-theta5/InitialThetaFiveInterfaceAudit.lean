import InitialThetaFiveCopy

namespace InitialThetaFiveGeometry
open SimpleGraph ThetaFiveMissing.InitialPatches
open Fin.NatCast

/-- Unabridged interface against the original graph-level hypotheses. -/
theorem raw_initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5) ∧
      (∀ i : Fin 12, i.val ≤ 5 → A i = B i))
    (htriple : ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
      v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
      Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  initial_three_seed_copies G hdeg hvt hmin hmissing htheta htriple

theorem forbidden_initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  initial_three_seed_copies G hdeg hvt
    (ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10) hmissing htheta htriple

#print axioms raw_initial_three_seed_copies
#print axioms forbidden_initial_three_seed_copies
end InitialThetaFiveGeometry
