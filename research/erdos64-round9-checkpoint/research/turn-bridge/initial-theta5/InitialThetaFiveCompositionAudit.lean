import InitialThetaFiveInline
import InitialPatchModelsStandalone

namespace InitialThetaFiveCompositionAudit
open SimpleGraph ThetaFiveMissing.InitialPatches
open Fin.NatCast

/-- The namespaced inline conclusion uses exactly the scout's checked graphs. -/
theorem compatible_global_graphs {V : Type*} [Fintype V]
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
  R9InitialSeedCertificate.InitialThetaFiveGeometry.raw_initial_three_seed_copies
    G hdeg hvt hmin hmissing htheta htriple

#print axioms compatible_global_graphs
end InitialThetaFiveCompositionAudit
