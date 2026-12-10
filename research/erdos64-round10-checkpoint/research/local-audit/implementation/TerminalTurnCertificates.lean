import FiniteGraphHelpers
import TurnVertexBridgeStandalone

/-! Exact full-turn witnesses extracted from Janus round9 Leaf090/094/127.
All unused diagnostic leaf proofs are omitted. No theorem statement is changed. -/
namespace ThetaFiveMissing.RemainingLeafCertificates
open SimpleGraph R9TurnReuse.FullTurnCertificate TurnVertexBridge
open Fin.NatCast

namespace Leaf090
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,31),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(27,30),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def pqLabels : Fin 12 → Fin 32 := ![2,0,4,5,6,7,8,9,1,10,11,12]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)
private def prLabels : Fin 12 → Fin 32 := ![2,0,13,14,15,3,17,16,1,10,11,12]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)
private def qrLabels : Fin 12 → Fin 32 := ![4,0,13,14,15,31,30,27,28,29,6,5]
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

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inr (witness.full_coverage f _hdeg _hvt))

#print axioms outcome
end Leaf090

namespace Leaf094
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,33),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def pqLabels : Fin 12 → Fin 34 := ![2,0,4,5,6,7,8,9,1,10,11,12]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)
private def prLabels : Fin 12 → Fin 34 := ![2,0,13,14,15,3,17,16,1,10,11,12]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)
private def qrLabels : Fin 12 → Fin 34 := ![4,0,13,14,15,33,32,27,28,29,6,5]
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

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inr (witness.full_coverage f _hdeg _hvt))

#print axioms outcome
end Leaf094

namespace Leaf127
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(7,31),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(21,30),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def pqLabels : Fin 12 → Fin 32 := ![9,1,10,11,12,2,0,4,5,6,7,8]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)
private def prLabels : Fin 12 → Fin 32 := ![9,1,16,17,3,23,22,21,30,31,7,8]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)
private def qrLabels : Fin 12 → Fin 32 := ![10,1,16,17,3,15,14,13,0,2,12,11]
def qr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph qrLabels (by decide) (by decide)
def witness : ThreeTurnWitness graph where
  center := 1
  p := 9
  q := 10
  r := 16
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

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inr (witness.full_coverage f _hdeg _hvt))

#print axioms outcome
end Leaf127

end ThetaFiveMissing.RemainingLeafCertificates
