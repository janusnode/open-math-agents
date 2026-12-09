import TurnVertexBridge

/-! Rigid subdivided K4 certificate. Literal graph and three actual C12 copies
from the theta5-missing scout. All injection and edge facts below are checked
by Lean kernel evaluation (`decide`), not Python correctness claims. -/
namespace TurnVertexBridge.RigidK4
open SimpleGraph FullTurnCertificate
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,3),(1,7),(1,8),(2,12),(2,18),(3,17),(3,21),(4,5),(5,6),(6,7),(8,9),(9,10),(10,11),(11,12),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21)]
def graph : SimpleGraph (Fin 22) := natEdgeGraph 22 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def pqLabels : Fin 12 → Fin 22 := ![2,0,4,5,6,7,1,8,9,10,11,12]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)

def prLabels : Fin 12 → Fin 22 := ![2,0,13,14,15,16,17,3,21,20,19,18]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)

def qrLabels : Fin 12 → Fin 22 := ![4,0,13,14,15,16,17,3,1,7,6,5]
def qr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph qrLabels (by decide) (by decide)

def witness : ThreeTurnWitness graph where
  center := 0
  p := 2
  q := 4
  r := 13
  pq := pq
  pr := pr
  qr := qr
  pq0 := rfl
  pq1 := rfl
  pq2 := rfl
  pr0 := rfl
  pr1 := rfl
  pr2 := rfl
  qr0 := rfl
  qr1 := rfl
  qr2 := rfl

theorem full_coverage {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : graph.Copy G)
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) : FullTurnCoverage G :=
  witness.full_coverage f hdeg hvt

theorem rejected_when_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmissing : ¬FullTurnCoverage G) : ¬Nonempty (graph.Copy G) :=
  witness.not_copy_of_missing hdeg hvt hmissing

#print axioms witness
#print axioms full_coverage
#print axioms rejected_when_missing
end TurnVertexBridge.RigidK4
