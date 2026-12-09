import TurnVertexBridge

/-! Finite initial-patch copy certificates. Ambient exhaustion is separate. -/
namespace ThetaFiveMissing.InitialPatches
open SimpleGraph FullTurnCertificate
open Fin.NatCast

namespace Prefix12
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix12

namespace Prefix14
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix14

namespace Prefix32
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix32

namespace Raw0
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,23),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(9,18),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,2,9,12,13,14,15,16,17,5,4,3,6,7,8,11,10,23,22,21,20,19,18]
def canonicalCopy : Prefix14.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix14.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw0

namespace Raw1
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(3,4),(4,5),(4,23),(6,7),(7,8),(7,18),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,4,7,12,13,14,15,16,17,2,3,5,6,11,10,9,8,23,22,21,20,19,18]
def canonicalCopy : Prefix32.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix32.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw1

namespace Raw2
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,25),(3,4),(4,5),(6,7),(7,8),(7,18),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 26 → Fin 26 := ![0,1,2,7,12,13,14,15,16,17,5,4,3,6,11,10,9,8,25,24,23,22,21,20,19,18]
def canonicalCopy : Prefix12.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix12.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw2

namespace Raw3
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,23),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(15,18),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,2,15,6,7,8,9,10,11,5,4,3,12,13,14,17,16,23,22,21,20,19,18]
def canonicalCopy : Prefix14.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix14.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw3

namespace Raw4
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(3,4),(4,5),(4,23),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(13,18),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,4,13,6,7,8,9,10,11,2,3,5,12,17,16,15,14,23,22,21,20,19,18]
def canonicalCopy : Prefix32.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix32.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw4

namespace Raw5
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,25),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(13,18),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 26 → Fin 26 := ![0,1,2,13,6,7,8,9,10,11,5,4,3,12,17,16,15,14,25,24,23,22,21,20,19,18]
def canonicalCopy : Prefix12.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix12.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

#print axioms canonical_copy_in_ambient
end Raw5

end ThetaFiveMissing.InitialPatches
