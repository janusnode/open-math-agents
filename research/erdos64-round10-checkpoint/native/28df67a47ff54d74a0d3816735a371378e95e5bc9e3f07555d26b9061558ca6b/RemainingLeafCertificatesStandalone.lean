import FiniteGraphHelpers
import TurnVertexBridgeStandalone

/-! Explicit soundness certificates for all remaining finite diagnostic rejections.
These prove the displayed outcomes for198 partial graphs; no exhaustion claim. -/
namespace ThetaFiveMissing.RemainingLeafCertificates
open SimpleGraph R9TurnReuse.FullTurnCertificate TurnVertexBridge
open Fin.NatCast

namespace Leaf000
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,22),(10,11),(11,12),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(23,29),(24,25),(26,27),(27,28),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,2,18,19,20,21,22,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf000

namespace Leaf001
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,28),(21,22),(22,23),(23,24),(23,27),(24,25),(26,27),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,2,18,19,20,28,29,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf001

namespace Leaf002
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,24),(23,27),(24,25),(26,27),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,4,5,6,7,8,9,1,10,26,27,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf002

namespace Leaf003
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,24),(23,27),(24,25),(26,27),(28,29),(29,30),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,18,19,20,21,22,28,29,30,31,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf003

namespace Leaf004
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(21,29),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,12,11,10,26,27,28,29,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf004

namespace Leaf005
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(23,29),(24,25),(26,27),(27,28),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,12,11,10,1,9,8,31,30,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf005

namespace Leaf006
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,22),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(25,29),(26,27),(27,28),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,2,18,19,20,21,22,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf006

namespace Leaf007
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,30),(25,29),(26,27),(27,28),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,18,19,20,21,22,23,24,30,31,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf007

namespace Leaf008
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,22),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(23,31),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,12,11,10,26,27,28,29,30,31,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf008

namespace Leaf009
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,31),(11,12),(14,15),(15,16),(16,17),(17,26),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 32 := ![0,4,5,6,7,8,9,1,14,15,16,17,26,27,28,29,30,31,10,11,12,2,18,19,20,21,22,23,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf009

namespace Leaf010
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(20,27),(21,22),(22,23),(23,24),(23,28),(24,25),(26,27),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,2,18,19,20,27,26,15,14,1,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf010

namespace Leaf011
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,31),(11,12),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(20,27),(21,22),(21,28),(22,23),(23,24),(24,25),(26,27),(28,29),(29,30),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,12,11,10,31,30,29,28,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf011

namespace Leaf012
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,31),(11,12),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,29),(23,24),(23,30),(24,25),(26,27),(27,28),(28,29),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 32 := ![0,2,18,19,20,21,22,29,28,27,26,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf012

namespace Leaf013
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,33),(11,12),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 34 := ![0,4,5,6,7,8,9,1,14,15,26,27,28,29,30,31,32,33,10,11,12,2,18,19,20,21,22,23,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf013

namespace Leaf014
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,24),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(20,28),(21,22),(21,27),(22,23),(24,25),(25,26),(26,27),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,2,12,11,10,24,25,26,27,21,22,23,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf014

namespace Leaf015
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,29),(13,14),(14,15),(16,17),(17,24),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![2,12,29,28,27,26,25,24,17,3,23,22,21,20,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf015

namespace Leaf016
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,31),(11,12),(13,14),(14,15),(16,17),(17,24),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
def graph : SimpleGraph (Fin 32) := natEdgeGraph 32 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 32 := ![0,4,5,6,7,8,9,1,16,17,24,25,26,27,28,29,30,31,10,11,12,2,18,19,20,21,22,23,3,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf016

namespace Leaf017
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,27),(24,25),(25,26),(26,27),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![0,4,5,6,7,8,9,1,12,24,25,26,27,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf017

namespace Leaf018
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,29),(14,15),(15,16),(16,17),(17,24),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
def graph : SimpleGraph (Fin 30) := natEdgeGraph 30 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 30 := ![2,12,29,28,27,26,25,24,17,3,23,22,21,20,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf018

namespace Leaf019
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(14,32),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,14,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf019

namespace Leaf020
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,30,29,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf020

namespace Leaf021
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(19,35),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,6,7,8,31,30,29,28,27,26,12,11,10,1,14,15,16,32,33,34,35,19,20,21,22,23,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf021

namespace Leaf022
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,39),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,24,25,3,17,16,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf022

namespace Leaf023
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,30,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf023

namespace Leaf024
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,27,26,12,11,10,1,14,15,16,17,3,25,24,23,22,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf024

namespace Leaf025
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,32),(10,11),(11,12),(12,26),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,30),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,26,27,28,29,30,31,8,9,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf025

namespace Leaf026
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,30),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf026

namespace Leaf027
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,30,29,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf027

namespace Leaf028
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,33),(31,34),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,30,33,32,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf028

namespace Leaf029
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(12,26),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,31,30,29,28,27,26,12,11,10,1,14,15,16,17,3,25,24,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf029

namespace Leaf030
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,37),(14,15),(14,32),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,14,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf030

namespace Leaf031
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(19,35),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,2,12,11,10,26,27,28,29,30,31,6,7,8,9,1,14,15,16,32,33,34,35,19,20,21,22,23,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf031

namespace Leaf032
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,24,25,3,17,16,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf032

namespace Leaf033
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(8,22),(9,32),(10,11),(10,26),(11,12),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,18,19,20,21,22,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf033

namespace Leaf034
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,10,26,27,28,29,32,33,34,35,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf034

namespace Leaf035
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,2,12,11,10,26,27,28,29,30,31,6,7,8,9,1,14,15,16,17,3,25,24,23,22,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf035

namespace Leaf036
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,28),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,26,27,28,29,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf036

namespace Leaf037
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(8,33),(9,34),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,18,19,20,21,22,23,24,32,33,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf037

namespace Leaf038
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(26,33),(27,28),(27,34),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,10,26,27,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf038

namespace Leaf039
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,10,26,27,28,29,34,35,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf039

namespace Leaf040
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(11,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,2,18,19,20,21,22,23,24,32,33,34,35,11,10,26,27,28,29,30,31,6,7,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf040

namespace Leaf041
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,2,12,11,10,26,27,28,29,30,31,6,7,8,9,1,14,15,16,17,3,25,24,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf041

namespace Leaf042
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(14,34),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,9,1,14,34,35,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf042

namespace Leaf043
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(19,31),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(30,35),(31,32),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,26,27,28,29,30,35,34,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf043

namespace Leaf044
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(30,35),(31,32),(31,36),(32,33),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,31,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf044

namespace Leaf045
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(19,37),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,2,12,11,10,26,27,28,29,30,31,32,33,8,9,1,14,15,16,34,35,36,37,19,20,21,22,23,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf045

namespace Leaf046
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(28,37),(29,30),(29,38),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,31,30,29,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf046

namespace Leaf047
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(30,37),(31,32),(31,38),(32,33),(34,35),(35,36),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![1,10,26,27,28,29,30,31,38,39,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf047

namespace Leaf048
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,41),(14,15),(15,16),(16,17),(16,34),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,24,25,3,17,16,34,35,36,37,38,39,40,41,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf048

namespace Leaf049
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(31,34),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,10,26,27,28,29,30,31,34,35,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf049

namespace Leaf050
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(29,34),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,33,32,31,30,29,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf050

namespace Leaf051
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(31,34),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,31,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf051

namespace Leaf052
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf052

namespace Leaf053
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,34),(23,24),(24,25),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(31,32),(32,33),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,31,30,29,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf053

namespace Leaf054
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,34),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(30,35),(31,32),(31,36),(32,33),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,10,26,27,28,29,30,31,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf054

namespace Leaf055
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,34),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,2,12,11,10,26,27,28,29,30,31,32,33,8,9,1,14,15,16,17,3,25,24,23,22,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf055

namespace Leaf056
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,28),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(31,34),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,31,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf056

namespace Leaf057
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,28),(26,27),(27,28),(28,29),(29,30),(29,34),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,26,27,28,29,34,35,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf057

namespace Leaf058
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,30),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,31,30,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf058

namespace Leaf059
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,30),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(31,34),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,31,30,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf059

namespace Leaf060
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(9,34),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,26,27,28,29,30,31,32,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf060

namespace Leaf061
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf061

namespace Leaf062
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(26,35),(27,28),(28,29),(29,30),(29,36),(30,31),(31,32),(32,33),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,33,32,31,30,29,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf062

namespace Leaf063
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(26,35),(27,28),(27,36),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,9,1,10,26,27,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf063

namespace Leaf064
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(28,35),(29,30),(30,31),(31,32),(31,36),(32,33),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,10,26,27,28,29,30,31,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf064

namespace Leaf065
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(31,32),(32,33),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,33,32,31,30,29,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf065

namespace Leaf066
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(29,30),(30,31),(30,35),(31,32),(31,36),(32,33),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,31,36,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf066

namespace Leaf067
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(32,35),(33,36),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,35,34,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf067

namespace Leaf068
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(11,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,2,18,19,20,21,22,23,24,34,35,36,37,11,10,26,27,28,29,30,31,32,33,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf068

namespace Leaf069
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(28,37),(29,30),(29,38),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,33,32,31,30,29,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf069

namespace Leaf070
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(29,30),(30,31),(30,37),(31,32),(31,38),(32,33),(34,35),(35,36),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 40 := ![1,10,26,27,28,29,30,31,38,39,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf070

namespace Leaf071
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(13,41),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,34),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 42 := ![0,2,12,11,10,26,27,28,29,30,31,32,33,8,9,1,14,15,16,17,3,25,24,34,35,36,37,38,39,40,41,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf071

namespace Leaf072
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(13,37),(14,15),(14,32),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,14,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf072

namespace Leaf073
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(14,15),(15,16),(15,26),(16,17),(16,32),(18,19),(19,20),(19,35),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![2,12,31,30,29,28,27,26,15,16,32,33,34,35,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf073

namespace Leaf074
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(13,39),(14,15),(15,16),(15,26),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,24,25,3,17,16,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf074

namespace Leaf075
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,22),(9,32),(10,11),(11,12),(12,31),(13,35),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,18,19,20,21,22,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf075

namespace Leaf076
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(13,37),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,10,11,12,31,30,29,28,27,26,15,16,17,3,25,24,23,22,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf076

namespace Leaf077
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(9,34),(10,11),(11,12),(12,31),(13,37),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,18,19,20,21,22,23,24,32,33,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf077

namespace Leaf078
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(13,37),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(28,34),(29,30),(29,33),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,14,15,26,27,28,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf078

namespace Leaf079
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(12,31),(13,39),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,10,11,12,31,30,29,28,27,26,15,16,17,3,25,24,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf079

namespace Leaf080
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,30),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,2,18,19,20,21,22,23,3,17,16,1,9,8,29,28,27,26,25,24,12,11,10,30,31,32,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf080

namespace Leaf081
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(30,31),(31,32),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,29,28,27,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf081

namespace Leaf082
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,16,30,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf082

namespace Leaf083
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,37),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,3,17,16,30,31,32,33,34,35,36,37,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf083

namespace Leaf084
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,6,7,8,29,28,27,26,25,24,12,11,10,1,16,17,3,23,22,21,20,30,31,32,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf084

namespace Leaf085
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,31),(7,8),(7,32),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,7,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf085

namespace Leaf086
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,29,28,27,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf086

namespace Leaf087
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,29,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf087

namespace Leaf088
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(30,31),(31,32),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,29,28,27,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf088

namespace Leaf089
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,29,28,27,26,25,24,12,11,10,1,16,17,3,23,22,30,31,32,33,34,35,36,37,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf089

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

namespace Leaf091
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,33),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,30),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,4,5,6,29,28,27,26,25,30,31,32,33,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf091

namespace Leaf092
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(13,35),(14,15),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,16,30,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf092

namespace Leaf093
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,3,17,16,30,31,32,33,34,35,36,37,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf093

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

namespace Leaf095
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,2,12,11,10,24,25,26,27,28,29,6,7,8,9,1,16,17,3,23,22,21,20,30,31,32,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf095

namespace Leaf096
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(7,30),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,33),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,2,12,11,10,1,9,8,7,30,31,32,33,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf096

namespace Leaf097
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,16,17,3,23,22,28,29,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf097

namespace Leaf098
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,24,25,26,27,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf098

namespace Leaf099
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,10,24,25,26,27,28,29,32,33,34,35,15,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf099

namespace Leaf100
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(30,31),(31,32),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![2,12,11,10,24,25,26,33,32,31,30,22,21,20,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf100

namespace Leaf101
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![1,9,8,7,6,29,28,27,26,25,24,10,11,12,2,18,19,20,21,22,30,31,32,33,34,35,13,14,15,3,17,16]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf101

namespace Leaf102
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,2,12,11,10,24,25,26,27,28,29,6,7,8,9,1,16,17,3,23,22,30,31,32,33,34,35,36,37,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf102

namespace Leaf103
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,33),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(27,32),(28,29),(29,30),(30,31),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,4,5,6,7,8,31,30,29,28,27,32,33,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf103

namespace Leaf104
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,30,29,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf104

namespace Leaf105
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(13,37),(14,15),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,16,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf105

namespace Leaf106
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,39),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,10,11,12,2,18,19,20,21,22,23,3,17,16,32,33,34,35,36,37,38,39,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf106

namespace Leaf107
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,28),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,29,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf107

namespace Leaf108
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf108

namespace Leaf109
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(29,30),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,29,28,27,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf109

namespace Leaf110
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,30,29,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf110

namespace Leaf111
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,2,12,11,10,24,25,26,27,28,29,30,31,8,9,1,16,17,3,23,22,21,20,32,33,34,35,36,37,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf111

namespace Leaf112
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,32,33,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf112

namespace Leaf113
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,30,29,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf113

namespace Leaf114
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,24,25,26,27,28,22,23,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf114

namespace Leaf115
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,33),(7,8),(7,34),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,7,34,35,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf115

namespace Leaf116
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,33),(27,28),(28,29),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,30,29,34,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf116

namespace Leaf117
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(29,30),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,2,12,11,10,1,9,8,31,30,29,28,27,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf117

namespace Leaf118
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,24,25,26,27,34,35,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf118

namespace Leaf119
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,10,24,25,26,27,28,29,34,35,13,14,15,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf119

namespace Leaf120
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,34,35,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf120

namespace Leaf121
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(30,33),(31,34),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,34,35,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf121

namespace Leaf122
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,35),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,27,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf122

namespace Leaf123
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,9,8,31,30,29,36,37,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf123

namespace Leaf124
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(13,37),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![1,9,8,31,30,29,28,27,26,25,24,10,11,12,2,18,19,20,21,22,32,33,34,35,36,37,13,14,15,3,17,16]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf124

namespace Leaf125
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,39),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,2,12,11,10,24,25,26,27,28,29,30,31,8,9,1,16,17,3,23,22,32,33,34,35,36,37,38,39,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf125

namespace Leaf126
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(11,30),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,35,34,33,32,31,30,11,12,2,18,19,20,21,22,23,3,17,16,1,10,29,28,27,26,25,24,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf126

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

namespace Leaf128
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,33),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(21,30),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![1,9,8,7,6,5,33,32,31,30,21,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf128

namespace Leaf129
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,33),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,4,5,33,32,27,28,29,10,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf129

namespace Leaf130
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(7,33),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![1,9,8,7,33,32,31,30,19,20,21,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf130

namespace Leaf131
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(16,33),(17,34),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,18,19,20,21,22,23,3,17,16,33,32,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf131

namespace Leaf132
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,33),(23,34),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,1,16,17,3,23,22,33,32,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf132

namespace Leaf133
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,9,8,7,6,5,4,30,31,32,33,26,27,28,29,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf133

namespace Leaf134
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,34),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,37,36,35,34,29,10,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf134

namespace Leaf135
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(6,7),(7,8),(8,9),(9,35),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,30,31,32,33,34,35,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf135

namespace Leaf136
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,35),(27,28),(27,36),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,2,12,11,10,29,28,27,26,35,34,33,32,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf136

namespace Leaf137
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,39),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,6,5,39,38,37,36,35,34,33,32,31,30,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf137

namespace Leaf138
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(14,30),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,14,30,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf138

namespace Leaf139
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,29,28,27,26,31,30,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf139

namespace Leaf140
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,37),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,29,28,27,26,25,24,11,2,18,19,20,21,22,23,3,17,16,30,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf140

namespace Leaf141
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,6,7,8,29,28,27,26,25,24,11,2,12,1,14,15,16,17,3,23,22,21,20,30,31,32,33,34,35,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf141

namespace Leaf142
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,30),(10,11),(11,24),(13,33),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,4,5,6,7,8,29,28,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf142

namespace Leaf143
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,33),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33)]
def graph : SimpleGraph (Fin 34) := natEdgeGraph 34 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 34 := ![0,4,5,6,7,8,29,28,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf143

namespace Leaf144
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,29,28,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf144

namespace Leaf145
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,29,28,27,26,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf145

namespace Leaf146
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,10,11,2,12,1,9,8,29,28,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf146

namespace Leaf147
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,29,28,27,26,25,24,11,2,12,1,14,15,16,17,3,23,22,30,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf147

namespace Leaf148
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(13,35),(14,15),(14,30),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,14,30,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf148

namespace Leaf149
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,6,29,28,27,26,25,24,12,1,14,15,16,30,31,32,33,34,35,10,11,2,18,19,20,21,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf149

namespace Leaf150
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![1,9,8,7,6,29,28,27,26,25,24,12,2,18,19,20,21,22,23,3,13,37,36,35,34,33,32,31,30,16,15,14]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf150

namespace Leaf151
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,10,11,2,12,24,25,26,27,28,29,6,7,8,9,1,14,15,16,17,3,23,22,21,20,30,31,32,33,34,35,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf151

namespace Leaf152
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(8,31),(9,32),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf152

namespace Leaf153
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,31),(27,28),(27,32),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,12,24,25,26,27,32,33,34,35,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf153

namespace Leaf154
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,10,35,34,33,32,31,30,22,21,20,19,18,2,12,24,25,26,27,28,29,6,7,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf154

namespace Leaf155
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,10,11,2,12,24,25,26,27,28,29,6,7,8,9,1,14,15,16,17,3,23,22,30,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf155

namespace Leaf156
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(14,32),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,14,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf156

namespace Leaf157
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,29,28,33,32,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf157

namespace Leaf158
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,33,32,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf158

namespace Leaf159
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,35),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,12,24,25,26,27,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf159

namespace Leaf160
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,12,24,25,26,27,28,29,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf160

namespace Leaf161
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,37),(12,24),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,27,26,25,24,12,2,18,19,20,21,22,23,3,17,16,32,33,34,35,36,37,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf161

namespace Leaf162
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,39),(14,15),(15,16),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![1,9,8,31,30,29,28,27,26,25,24,12,2,18,19,20,21,22,23,3,13,39,38,37,36,35,34,33,32,16,15,14]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf162

namespace Leaf163
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,12,24,25,26,27,28,29,34,35,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf163

namespace Leaf164
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,27,26,25,24,12,1,14,15,16,17,3,23,22,21,20,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf164

namespace Leaf165
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,10,11,2,12,1,9,8,31,30,29,28,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf165

namespace Leaf166
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,10,11,2,12,1,9,8,31,30,29,28,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf166

namespace Leaf167
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(29,32),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf167

namespace Leaf168
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,32),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf168

namespace Leaf169
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf169

namespace Leaf170
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf170

namespace Leaf171
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,35),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,33),(27,28),(28,29),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![1,12,24,25,26,27,28,29,34,35,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf171

namespace Leaf172
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,33),(27,28),(27,34),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,27,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf172

namespace Leaf173
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,35),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,29,28,33,32,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf173

namespace Leaf174
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,30),(29,34),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,31,30,29,28,33,32,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf174

namespace Leaf175
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(30,33),(31,34),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,10,11,2,12,1,9,8,31,30,33,32,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf175

namespace Leaf176
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,35),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,12,24,25,26,27,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf176

namespace Leaf177
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,37),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,35),(29,30),(29,36),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,12,24,25,26,27,28,29,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf177

namespace Leaf178
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,37),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,10,37,36,35,34,33,32,22,21,20,19,18,2,12,24,25,26,27,28,29,30,31,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf178

namespace Leaf179
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(13,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,31,30,29,28,27,26,25,24,12,1,14,15,16,17,3,23,22,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf179

namespace Leaf180
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(13,35),(14,15),(14,30),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,14,30,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf180

namespace Leaf181
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(15,16),(15,24),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![10,11,29,28,27,26,25,24,15,16,30,31,32,33,34,35]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf181

namespace Leaf182
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(13,37),(14,15),(15,16),(15,24),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,10,11,29,28,27,26,25,24,15,14,1,12,2,18,19,20,21,22,23,3,17,16,30,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf182

namespace Leaf183
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(13,35),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,29,28,27,26,25,24,15,16,17,3,23,22,21,20,30,31,32,33,34,35,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf183

namespace Leaf184
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,32),(10,11),(11,29),(13,35),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,31,30,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf184

namespace Leaf185
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(13,35),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,32),(27,28),(27,31),(28,29),(30,31),(32,33),(33,34),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,10,11,2,12,1,14,15,24,25,26,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf185

namespace Leaf186
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,12,2,11,29,28,27,26,25,24,15,16,17,3,23,22,30,31,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf186

namespace Leaf187
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(14,32),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,14,32,33,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf187

namespace Leaf188
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(29,30),(29,35),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,12,31,30,29,28,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf188

namespace Leaf189
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,37),(12,31),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,14,15,24,25,26,27,28,29,30,31,12,2,11,10,37,36,35,34,33,32,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf189

namespace Leaf190
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(20,32),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,12,31,30,29,28,27,26,25,24,15,16,17,3,23,22,21,20,32,33,34,35,36,37,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf190

namespace Leaf191
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(9,34),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,33,32,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf191

namespace Leaf192
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(12,31),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,34),(27,28),(27,33),(28,29),(29,30),(30,31),(32,33),(34,35)]
def graph : SimpleGraph (Fin 36) := natEdgeGraph 36 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 36 := ![0,4,5,6,7,8,9,1,14,15,24,25,26,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf192

namespace Leaf193
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(26,34),(27,28),(27,33),(28,29),(29,30),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,10,11,2,12,1,14,15,24,25,26,34,35,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf193

namespace Leaf194
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,34),(29,30),(29,33),(30,31),(32,33),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![1,12,31,30,29,28,34,35,36,37,13,3,17,16,15,14]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf194

namespace Leaf195
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,37),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(29,30),(29,35),(30,31),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 16 → Fin 38 := ![0,4,5,6,7,8,9,1,12,31,30,29,28,36,37,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf195

namespace Leaf196
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,37),(12,31),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 38 := ![0,4,5,6,7,8,9,1,14,15,24,25,26,27,28,29,30,31,12,2,11,10,37,36,35,34,33,32,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf196

namespace Leaf197
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,32),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def cycleLabels : Fin 32 → Fin 40 := ![0,4,5,6,7,8,9,1,12,31,30,29,28,27,26,25,24,15,16,17,3,23,22,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph cycleLabels (by decide) (by decide)

theorem outcome {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : graph.Copy G) (_hdeg : ∀ v, G.degree v = 3)
    (_hvt : ∀ x y, ∃ g : G ≃g G, g x = y) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ FullTurnCoverage G :=
  Or.inr (Or.inl ⟨f.comp cycle⟩)

#print axioms outcome
end Leaf197

end ThetaFiveMissing.RemainingLeafCertificates
