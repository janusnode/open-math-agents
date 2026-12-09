import TurnVertexBridge

/-! Kernel-checked C16/C32 witnesses for every final finite diagnostic leaf.
This proves leaf soundness only. It does not assert exhaustiveness of the
Python contact enumeration or the initial theta5-to-patch classification.
Generic graph/cycle constructors are from the checked Janus round8 theory. -/
namespace ThetaFiveMissing.FinalLeafCertificates
open SimpleGraph FullTurnCertificate
open Fin.NatCast

namespace Leaf000
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(4,36),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,36,37,38,39,40,41,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf000

namespace Leaf001
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,37),(23,24),(23,38),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,39,38,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf001

namespace Leaf002
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,39,38,32,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf002

namespace Leaf003
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,39),(21,22),(21,40),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf003

namespace Leaf004
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,39),(23,24),(23,40),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,22,23,40,41,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf004

namespace Leaf005
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(10,11),(10,41),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,18,19,20,21,22,23,24,32,33,34,35,11,10,41,40,39,38,37,36,6,7,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf005

namespace Leaf006
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,43),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,26,27,28,29,30,31,8,7,6,36,37,38,39,40,41,42,43,9,1,10,11,35,34,33,32,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf006

namespace Leaf007
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,39),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(24,25),(24,32),(25,36),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,31,30,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf007

namespace Leaf008
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,39),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(23,36),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,31,30,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf008

namespace Leaf009
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,24),(23,36),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,8,31,30,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf009

namespace Leaf010
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,39),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,37),(23,24),(23,38),(24,25),(24,32),(26,27),(27,28),(28,29),(28,36),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,18,19,20,21,22,23,38,39,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf010

namespace Leaf011
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(28,36),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,12,11,35,34,33,32,24,25,3,17,16,15,14,1,9,41,40,39,38,37,36,28,29,30,31,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf011

namespace Leaf012
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,39),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(22,23),(23,24),(23,38),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,18,19,20,21,22,23,38,39,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf012

namespace Leaf013
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,38,39,40,41,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf013

namespace Leaf014
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,37),(23,24),(23,38),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,39,38,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf014

namespace Leaf015
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,39,38,32,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf015

namespace Leaf016
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,39),(21,22),(21,40),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,41,40,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf016

namespace Leaf017
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,39),(23,24),(23,40),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,22,23,40,41,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf017

namespace Leaf018
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,41),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,18,19,20,21,22,23,24,32,33,34,35,11,10,41,40,39,38,37,36,30,31,8,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf018

namespace Leaf019
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,43),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,35,34,33,32,24,25,3,17,16,15,14,1,9,43,42,41,40,39,38,37,36,30,31,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf019

namespace Leaf020
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(13,36),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,1,14,41,40,39,38,37,36,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf020

namespace Leaf021
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(17,36),(18,19),(19,20),(20,21),(20,39),(21,22),(21,40),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,14,41,40,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf021

namespace Leaf022
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,41),(11,12),(11,35),(12,31),(14,15),(15,16),(15,26),(16,17),(17,36),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![3,17,36,37,38,39,40,41,10,11,35,34,33,32,24,25]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf022

namespace Leaf023
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,43),(15,16),(15,26),(16,17),(17,36),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,31,30,29,28,27,26,15,16,17,36,37,38,39,40,41,42,43,14,1,10,11,35,34,33,32,24,25,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf023

namespace Leaf024
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(29,36),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,12,11,35,34,33,32,24,25,3,17,16,15,26,27,28,29,36,37,38,39,40,41,14,1,9,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf024

namespace Leaf025
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(4,38),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,31,30,29,28,27,26,15,14,41,40,39,38,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf025

namespace Leaf026
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,38,39,40,41,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf026

namespace Leaf027
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,37),(23,24),(23,38),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,14,41,40,39,38,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf027

namespace Leaf028
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,14,41,40,39,38,32,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf028

namespace Leaf029
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,41),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(20,39),(21,22),(21,40),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,14,41,40,21,22,23,24,25,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf029

namespace Leaf030
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,41),(11,12),(11,35),(12,31),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,18,19,20,21,22,23,24,32,33,34,35,11,10,41,40,39,38,37,36,27,26,15,14,1,9,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf030

namespace Leaf031
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(14,43),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(27,36),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,35,34,33,32,24,25,3,17,16,15,26,27,36,37,38,39,40,41,42,43,14,1,9,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf031

namespace Leaf032
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,36),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,36,37,38,39,40,41,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf032

namespace Leaf033
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,41,40,39,38,30,22,21,20,19,18,2,12,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf033

namespace Leaf034
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,41,40,32,31,30,22,21,20,19,18,2,12,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf034

namespace Leaf035
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(10,11),(10,41),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,12,24,25,26,27,28,29,8,7,6,36,37,38,39,40,41,10,1,16,17,3,23,22,30,31,32,33,34,35,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf035

namespace Leaf036
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,43),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,18,19,20,21,22,30,31,32,33,34,35,13,14,15,3,17,16,1,9,43,42,41,40,39,38,37,36,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf036

namespace Leaf037
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,31),(27,28),(28,29),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,29,28,27,26,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf037

namespace Leaf038
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,36),(27,28),(28,29),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,29,28,27,26,36,37,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf038

namespace Leaf039
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,36),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,37,36,26,25,24,12,11,10,1,16,17,3,23,22,30,31,32,33,34,35,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf039

namespace Leaf040
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,39),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,29,28,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf040

namespace Leaf041
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,8,29,28,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf041

namespace Leaf042
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![1,9,39,38,37,36,30,22,21,20,19,18,2,12,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf042

namespace Leaf043
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,39),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(30,31),(31,32),(32,33),(32,36),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![1,10,39,38,37,36,32,33,34,35,13,14,15,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf043

namespace Leaf044
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(30,31),(31,32),(32,33),(32,36),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,41,40,39,38,37,36,32,31,30,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf044

namespace Leaf045
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(14,37),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(34,38),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,12,24,25,26,27,28,29,8,9,39,38,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf045

namespace Leaf046
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,38,39,40,41,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf046

namespace Leaf047
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,24,25,26,27,28,36,37,31,32,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf047

namespace Leaf048
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,39),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,12,11,10,1,9,8,29,28,36,37,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf048

namespace Leaf049
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,8,29,28,36,37,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf049

namespace Leaf050
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,38),(33,34),(34,35),(35,37),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![1,9,39,38,32,31,30,22,21,20,19,18,2,12,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf050

namespace Leaf051
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(34,38),(35,37),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,41,40,39,38,34,33,32,31,30,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf051

namespace Leaf052
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,24,25,26,27,28,36,37,38,39,33,34,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf052

namespace Leaf053
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(34,40),(35,39),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,8,29,28,36,37,38,39,35,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf053

namespace Leaf054
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,41),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,10,41,40,39,38,37,36,28,27,26,25,24,12,2,18,19,20,21,22,23,3,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf054

namespace Leaf055
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,43),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,7,8,9,43,42,41,40,39,38,37,36,28,27,26,25,24,12,2,18,19,20,21,22,23,3,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf055

namespace Leaf056
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,36),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,36,37,38,39,40,41,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf056

namespace Leaf057
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(33,37),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 38 := ![0,2,18,19,20,21,22,23,3,17,16,1,10,24,25,26,27,28,29,30,31,8,7,6,36,37,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf057

namespace Leaf058
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,31),(9,43),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,1,9,43,42,41,40,39,38,37,36,6,7,8,31,30,29,28,27,26,25,32,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf058

namespace Leaf059
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,30),(21,22),(21,36),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,30,31,8,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf059

namespace Leaf060
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,39),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,28),(21,22),(21,36),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,2,18,19,20,21,36,37,38,39,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf060

namespace Leaf061
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(28,36),(29,30),(30,31),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,12,11,10,24,25,32,33,34,35,15,3,17,16,1,9,41,40,39,38,37,36,28,29,30,31,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf061

namespace Leaf062
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(13,38),(14,15),(14,37),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,24,25,26,27,28,29,30,36,37,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf062

namespace Leaf063
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(18,37),(19,20),(19,38),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,38,39,40,41,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf063

namespace Leaf064
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,38,39,40,41,9,8,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf064

namespace Leaf065
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,41),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(34,38),(35,37),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,9,8,31,30,36,37,35,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf065

namespace Leaf066
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(12,39),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 40 := ![0,2,18,19,20,21,22,23,3,17,16,1,9,8,31,30,36,37,38,39,12,11,10,24,25,32,33,34,35,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf066

namespace Leaf067
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(9,43),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(30,36),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,24,25,32,33,34,35,15,3,17,16,1,9,43,42,41,40,39,38,37,36,30,31,8,7,6,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf067

namespace Leaf068
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(9,36),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,41,40,39,38,37,36,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf068

namespace Leaf069
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,35),(6,7),(7,8),(7,36),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(21,37),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 38 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,36,37,21,20,19,30,31,32,33,34,35,5,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf069

namespace Leaf070
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,43),(5,6),(5,35),(6,7),(7,8),(7,36),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,1,16,17,3,23,22,21,20,19,30,31,32,33,34,35,5,6,7,36,37,38,39,40,41,42,43,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf070

namespace Leaf071
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,36),(27,28),(27,34),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,29,28,27,26,36,37,38,39,40,41,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf071

namespace Leaf072
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,39),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,36),(27,28),(27,32),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![1,9,8,7,6,5,4,39,38,37,36,26,27,28,29,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf072

namespace Leaf073
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,36),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,6,5,35,34,33,32,36,37,38,39,40,41,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf073

namespace Leaf074
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(16,38),(17,37),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,18,19,20,21,22,23,3,17,16,38,39,40,41,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf074

namespace Leaf075
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(22,38),(23,37),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,16,17,3,23,22,38,39,40,41,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf075

namespace Leaf076
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,38),(27,28),(27,37),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,8,7,6,5,4,41,40,39,38,26,27,28,29,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf076

namespace Leaf077
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,41),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,38),(29,37),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,35,34,36,37,29,10,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf077

namespace Leaf078
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(11,39),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 40 := ![0,2,12,11,39,38,37,36,34,33,32,31,30,19,20,21,22,23,3,17,16,1,10,29,28,27,26,25,24,15,14,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf078

namespace Leaf079
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,43),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(34,36),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,6,5,35,34,36,37,38,39,40,41,42,43,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf079

namespace Leaf080
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(11,38),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,18,19,20,21,22,23,3,17,16,1,10,11,38,39,40,41,42,43,5,6,7,37,36,35,34,33,32,31,30,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf080

namespace Leaf081
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(21,36),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
def graph : SimpleGraph (Fin 38) := natEdgeGraph 38 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 38 := ![0,4,30,31,32,33,34,35,36,21,22,23,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf081

namespace Leaf082
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(21,38),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![1,9,8,7,6,5,41,40,39,38,21,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf082

namespace Leaf083
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,38),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,39),(27,28),(27,40),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,41,40,27,28,29,10,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf083

namespace Leaf084
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,38),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(36,39),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![1,9,8,7,37,36,39,38,19,20,21,22,23,3,17,16]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf084

namespace Leaf085
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,38),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,1,16,17,3,23,22,21,20,19,38,39,40,41,42,43,5,6,7,37,36,35,34,33,32,31,30,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf085

namespace Leaf086
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,33),(23,38),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,1,16,17,3,23,22,33,32,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf086

namespace Leaf087
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,33),(27,28),(27,38),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,37,36,35,34,33,26,25,24,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf087

namespace Leaf088
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,33),(29,38),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,29,28,33,34,35,36,37,7,6,5,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf088

namespace Leaf089
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,41),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,39),(27,28),(27,40),(28,29),(30,31),(31,32),(32,33),(33,34),(33,38),(34,35),(35,36),(36,37),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,2,12,11,10,29,28,27,26,39,38,33,32,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf089

namespace Leaf090
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(33,38),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,6,5,43,42,41,40,39,38,33,32,31,30,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf090

namespace Leaf091
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(16,39),(17,40),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,2,18,19,20,21,22,23,3,17,16,39,38,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf091

namespace Leaf092
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,39),(23,40),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,2,12,11,10,1,16,17,3,23,22,39,38,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf092

namespace Leaf093
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,39),(27,28),(27,40),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![1,9,8,7,6,5,4,30,31,38,39,26,27,28,29,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf093

namespace Leaf094
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,39),(29,40),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,4,5,43,42,41,40,29,10,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf094

namespace Leaf095
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(6,7),(7,8),(7,37),(8,9),(9,41),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,30,31,38,39,40,41,9,1,16,17,3,15,14,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf095

namespace Leaf096
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,43),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,41),(27,28),(27,42),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,2,12,11,10,29,28,27,26,41,40,39,38,31,30,4]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf096

namespace Leaf097
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(5,45),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(31,38),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(41,42),(42,43),(43,44),(44,45)]
def graph : SimpleGraph (Fin 46) := natEdgeGraph 46 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 46 := ![0,2,12,11,10,29,28,27,26,25,24,15,3,17,16,1,9,8,7,6,5,45,44,43,42,41,40,39,38,31,30,4]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf097

namespace Leaf098
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(4,36),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,36,37,38,39,40,41,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf098

namespace Leaf099
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf099

namespace Leaf100
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,41),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,36,37,38,39,40,41,12,1,9,8,29,28,27,26,25,24,11,10,35,34,33,32,31,30,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf100

namespace Leaf101
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,43),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,36,37,38,39,40,41,42,43,9,1,12,2,18,19,20,21,22,23,3,17,16,30,31,32,33,34,35,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf101

namespace Leaf102
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(10,35),(11,24),(13,36),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,29,28,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf102

namespace Leaf103
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,39),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,36),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,9,1,12,39,38,37,36,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf103

namespace Leaf104
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(22,28),(23,36),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,37,36,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf104

namespace Leaf105
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(26,36),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,29,28,27,26,36,37,38,39,40,41,9,1,12,2,11,10,35,34,33,32,31,30,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf105

namespace Leaf106
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf106

namespace Leaf107
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(22,37),(23,38),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,10,11,2,12,1,9,8,29,28,36,37,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf107

namespace Leaf108
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf108

namespace Leaf109
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,41),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,12,41,40,39,38,37,36,28,27,26,25,24,11,10,35,34,33,32,31,30,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf109

namespace Leaf110
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,43),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,7,8,9,43,42,41,40,39,38,37,36,28,27,26,25,24,11,10,35,34,33,32,31,30,16,17,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf110

namespace Leaf111
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(4,36),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,36,37,38,39,40,41,9,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf111

namespace Leaf112
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf112

namespace Leaf113
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf113

namespace Leaf114
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(30,40),(31,32),(31,39),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,30,31,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf114

namespace Leaf115
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,32,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf115

namespace Leaf116
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,41),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,36,37,38,39,40,41,12,1,9,8,29,28,27,26,25,24,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf116

namespace Leaf117
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,36),(7,8),(8,9),(8,29),(9,43),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,36,37,38,39,40,41,42,43,9,8,29,28,27,26,25,24,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf117

namespace Leaf118
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,36),(27,28),(28,29),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,9,39,38,30,31,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf118

namespace Leaf119
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(26,36),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,29,28,27,26,36,37,38,39,40,41,9,1,12,2,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf119

namespace Leaf120
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(23,36),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,10,11,2,12,1,9,8,29,28,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf120

namespace Leaf121
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,39),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,10,11,2,12,1,9,8,29,28,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf121

namespace Leaf122
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,31),(30,31),(30,36),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,10,11,2,12,1,9,8,29,28,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf122

namespace Leaf123
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf123

namespace Leaf124
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf124

namespace Leaf125
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,39),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(30,38),(31,32),(32,33),(33,34),(33,37),(34,35),(36,37),(38,39)]
def graph : SimpleGraph (Fin 40) := natEdgeGraph 40 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 40 := ![0,4,5,6,7,8,9,39,38,30,31,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf125

namespace Leaf126
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,39,38,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf126

namespace Leaf127
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(30,40),(31,32),(31,39),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,30,31,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf127

namespace Leaf128
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,41),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,41,40,32,31,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf128

namespace Leaf129
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(12,41),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,12,41,40,39,38,37,36,28,27,26,25,24,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf129

namespace Leaf130
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(9,43),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(28,36),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,7,8,9,43,42,41,40,39,38,37,36,28,27,26,25,24,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf130

namespace Leaf131
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(13,36),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,1,14,41,40,39,38,37,36,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf131

namespace Leaf132
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(17,36),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,1,14,41,40,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf132

namespace Leaf133
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(12,41),(14,15),(15,16),(15,24),(16,17),(17,36),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![2,12,41,40,39,38,37,36,17,3,23,22,21,20,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf133

namespace Leaf134
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,43),(15,16),(15,24),(16,17),(17,36),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,10,11,29,28,27,26,25,24,15,16,17,36,37,38,39,40,41,42,43,14,1,12,2,18,19,20,21,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf134

namespace Leaf135
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(27,36),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,12,2,18,19,20,21,22,23,3,17,16,15,14,41,40,39,38,37,36,27,28,29,11,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf135

namespace Leaf136
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(4,38),(5,6),(5,37),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,38,39,40,41,14,15,24,25,26,27,28,29,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf136

namespace Leaf137
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(20,37),(21,22),(21,38),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,10,11,2,12,1,14,41,40,39,38,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf137

namespace Leaf138
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(30,38),(31,32),(31,37),(32,33),(33,34),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,10,11,2,12,1,14,41,40,39,38,30,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf138

namespace Leaf139
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,38),(33,34),(33,37),(34,35),(36,37),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,10,35,34,33,32,38,39,40,41,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf139

namespace Leaf140
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,41),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(32,40),(33,34),(33,39),(34,35),(36,37),(37,38),(38,39),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 42 := ![0,4,5,6,7,8,9,1,14,41,40,32,33,34,35,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf140

namespace Leaf141
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(12,41),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41)]
def graph : SimpleGraph (Fin 42) := natEdgeGraph 42 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 42 := ![0,4,5,6,7,8,9,1,12,41,40,39,38,37,36,25,26,27,28,29,11,10,35,34,33,32,31,30,22,23,3,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf141

namespace Leaf142
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(14,43),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(25,36),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(36,37),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,4,5,6,7,8,9,1,14,43,42,41,40,39,38,37,36,25,24,15,16,17,3,23,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf142

namespace Leaf143
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,43),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(38,40),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,4,5,6,7,8,9,1,14,43,42,41,40,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf143

namespace Leaf144
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(16,32),(17,40),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(30,43),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![2,12,31,30,43,42,41,40,17,3,23,22,21,20,19,18]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf144

namespace Leaf145
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,47),(15,16),(15,24),(16,17),(16,32),(17,40),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43),(43,44),(44,45),(45,46),(46,47)]
def graph : SimpleGraph (Fin 48) := natEdgeGraph 48 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 48 := ![0,4,5,6,7,8,9,1,14,47,46,45,44,43,42,41,40,17,16,15,24,25,26,27,28,29,30,31,12,2,11,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf145

namespace Leaf146
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(4,40),(5,6),(5,27),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,43),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,4,5,27,28,29,30,31,12,1,14,15,16,17,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf146

namespace Leaf147
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,43),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(27,37),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(36,40),(37,38),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 44 := ![0,10,11,2,12,1,14,15,24,25,26,27,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf147

namespace Leaf148
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,45),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(27,40),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43),(43,44),(44,45)]
def graph : SimpleGraph (Fin 46) := natEdgeGraph 46 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 46 := ![0,4,5,6,7,8,9,1,12,31,30,29,28,27,40,41,42,43,44,45,14,15,16,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf148

namespace Leaf149
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(4,42),(5,6),(5,41),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,45),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,40),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(42,43),(43,44),(44,45)]
def graph : SimpleGraph (Fin 46) := natEdgeGraph 46 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 46 := ![0,4,5,41,40,25,26,27,28,29,30,31,12,2,11,10]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf149

namespace Leaf150
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,45),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(20,41),(21,22),(21,42),(22,23),(24,25),(25,26),(25,40),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(42,43),(43,44),(44,45)]
def graph : SimpleGraph (Fin 46) := natEdgeGraph 46 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 46 := ![0,10,11,2,12,1,14,45,44,43,42,21,22,23,3,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf150

namespace Leaf151
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,45),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,40),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(36,42),(37,38),(37,41),(38,39),(40,41),(42,43),(43,44),(44,45)]
def graph : SimpleGraph (Fin 46) := natEdgeGraph 46 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 16 → Fin 46 := ![0,10,11,2,12,1,14,15,24,25,40,41,37,38,39,13]
def cycle : (cycleGraph 16).Copy graph :=
  copyOfNext (n := 14) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inl ⟨f.comp cycle⟩

#print axioms outcome
end Leaf151

namespace Leaf152
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,43),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,40),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43)]
def graph : SimpleGraph (Fin 44) := natEdgeGraph 44 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 44 := ![0,10,11,43,42,41,40,25,24,15,14,1,12,2,18,19,20,21,22,23,3,17,16,32,33,34,35,36,37,38,39,13]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf152

namespace Leaf153
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(14,47),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,40),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(40,41),(41,42),(42,43),(43,44),(44,45),(45,46),(46,47)]
def graph : SimpleGraph (Fin 48) := natEdgeGraph 48 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 32 → Fin 48 := ![0,4,5,6,7,8,9,1,14,47,46,45,44,43,42,41,40,25,24,15,16,17,3,23,22,21,20,19,18,2,11,10]
def cycle : (cycleGraph 32).Copy graph :=
  copyOfNext (n := 30) graph labels (by decide) (by decide)

theorem outcome {V : Type*} (G : SimpleGraph V) (f : graph.Copy G) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  Or.inr ⟨f.comp cycle⟩

#print axioms outcome
end Leaf153

end ThetaFiveMissing.FinalLeafCertificates
