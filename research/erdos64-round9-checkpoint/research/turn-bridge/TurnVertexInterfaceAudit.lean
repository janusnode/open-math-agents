import TurnVertexBridgeInline

namespace TurnVertexInterfaceAudit
open SimpleGraph TurnVertexBridge
open Fin.NatCast

/-- Exact unabridged ordered-coverage target; no girth or theta premises. -/
theorem raw_full_coverage {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ThreeTurnWitness H) (f : H.Copy G)
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w :=
  T.full_coverage f hdeg hvt

theorem raw_rejection {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ThreeTurnWitness H) (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w) :
    ¬Nonempty (H.Copy G) :=
  T.not_copy_of_missing hdeg hvt hmissing

theorem rigidK4_raw_rejection {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w) :
    ¬Nonempty (TurnVertexBridge.RigidK4.graph.Copy G) :=
  TurnVertexBridge.RigidK4.rejected_when_missing G hdeg hvt hmissing

#print axioms raw_full_coverage
#print axioms raw_rejection
#print axioms rigidK4_raw_rejection
end TurnVertexInterfaceAudit
