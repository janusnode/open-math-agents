import FiniteGraphHelpers
import TurnVertexBridgeStandalone

/-! Exact finite rejection certificates for three old theta5 diagnostic models.
Each stores actual C12 copies through all three turns at one vertex.
The ambient theorem needs only cubic degree, vertex transitivity, and failure
of full ordered C12 coverage. Python generated the arrays; Lean checks them. -/

namespace ThetaFiveMissing.OldModels
open SimpleGraph R9TurnReuse.FullTurnCertificate TurnVertexBridge
open Fin.NatCast

namespace MissingPair11
def edges : List (ℕ × ℕ) := [(0,2),(0,3),(0,4),(1,7),(1,8),(1,13),(2,12),(2,18),(3,17),(3,26),(4,5),(5,6),(6,7),(8,9),(9,10),(10,11),(11,12),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(25,26)]
def graph : SimpleGraph (Fin 27) := natEdgeGraph 27 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def pqLabels : Fin 12 → Fin 27 := ![2,0,3,26,25,24,23,22,21,20,19,18]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)

def prLabels : Fin 12 → Fin 27 := ![2,0,4,5,6,7,1,8,9,10,11,12]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)

def qrLabels : Fin 12 → Fin 27 := ![3,0,4,5,6,7,1,13,14,15,16,17]
def qr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph qrLabels (by decide) (by decide)

def witness : ThreeTurnWitness graph where
  center := 0
  p := 2
  q := 3
  r := 4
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
end MissingPair11

namespace MissingPair15
def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,7),(1,8),(1,17),(2,12),(2,18),(3,16),(3,17),(3,22),(4,5),(5,6),(6,7),(8,9),(9,10),(10,11),(11,12),(13,14),(14,15),(15,16),(18,19),(19,20),(20,21),(21,22)]
def graph : SimpleGraph (Fin 23) := natEdgeGraph 23 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def pqLabels : Fin 12 → Fin 23 := ![2,0,4,5,6,7,1,8,9,10,11,12]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)

def prLabels : Fin 12 → Fin 23 := ![2,0,13,14,15,16,3,22,21,20,19,18]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)

def qrLabels : Fin 12 → Fin 23 := ![4,0,13,14,15,16,3,17,1,7,6,5]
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
end MissingPair15

namespace RepeatedPair33
def edges : List (ℕ × ℕ) := [(0,2),(0,3),(0,6),(1,9),(1,10),(1,15),(2,4),(2,14),(3,19),(3,26),(4,20),(4,27),(5,25),(5,26),(5,32),(6,7),(7,8),(8,9),(10,11),(11,12),(12,13),(13,14),(15,16),(16,17),(17,18),(18,19),(20,21),(21,22),(22,23),(23,24),(24,25),(27,28),(28,29),(29,30),(30,31),(31,32)]
def graph : SimpleGraph (Fin 33) := natEdgeGraph 33 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def pqLabels : Fin 12 → Fin 33 := ![2,0,3,26,5,25,24,23,22,21,20,4]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)

def prLabels : Fin 12 → Fin 33 := ![2,0,6,7,8,9,1,10,11,12,13,14]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)

def qrLabels : Fin 12 → Fin 33 := ![3,0,6,7,8,9,1,15,16,17,18,19]
def qr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph qrLabels (by decide) (by decide)

def witness : ThreeTurnWitness graph where
  center := 0
  p := 2
  q := 3
  r := 6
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
end RepeatedPair33

end ThetaFiveMissing.OldModels
