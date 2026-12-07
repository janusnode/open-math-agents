import FullTurnWitnessParser

/-! A ground witness from the independently enumerated final theta2 patch.
Only finite parser and edge-list validity are evaluated; generic semantics
then yield an actual C32 in every injective ambient realization. -/

namespace FullTurnCertificate
open SimpleGraph

def auditedFinalEdges : List (ℕ × ℕ) :=
  [(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,40),(5,6),(6,7),(6,47),(7,8),(7,25),(8,9),(9,10),(9,49),(10,11),(11,33),(12,13),(13,14),(13,34),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40),(39,41),(41,42),(42,43),(42,48),(43,44),(44,45),(45,46),(46,47),(48,49)]

def auditedFinalC32 : List ℕ :=
  [0,1,21,22,23,24,25,7,8,9,49,48,42,43,44,45,46,47,6,5,4,3,2,12,13,14,15,16,17,18,19,20]

def auditedFinalCode : String := "CW01LMNOP789nmghijkl65432CDEFGHIJK"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem auditedFinal_parse : parseWitness auditedFinalCode.toList =
    some (.cycle32 auditedFinalC32,[]) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem auditedFinal_check : checkWitness auditedFinalEdges auditedFinalCode.toList =
    some [] := by decide

theorem auditedFinal_cycle32 {V : Type*} {G : SimpleGraph V}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices auditedFinalEdges))
    (hadj : ∀ u v, (u,v) ∈ auditedFinalEdges → G.Adj (F u) (F v)) :
    cycleGraph 32 ⊑ G := by
  have hv := valid_of_checked_parsed auditedFinal_parse auditedFinal_check
  exact contains32_of_valid F hF hadj hv

#print axioms auditedFinal_parse
#print axioms auditedFinal_check
#print axioms auditedFinal_cycle32
end FullTurnCertificate
