import Mathlib
namespace ThetaThreeFirstTurnCoded
open SimpleGraph
def MirrorGoal : Prop :=
let B : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(1,20),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
let F (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈B ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
∀ (V : Type) (G : SimpleGraph V),
(∃ p ∈ [(29,0x4dc6da6585d6554040),(28,0x4d26da6585d6554040),(25,0x4d24503d85d6554040)], (F p.1 p.2) ⊑ G) ↔ (∃ p ∈ [(29,0x2dc6da6585d6554040),(28,0x2ca6da6585d6554040),(25,0x2ca2481d85d6554040)], (F p.1 p.2) ⊑ G)
end ThetaThreeFirstTurnCoded
