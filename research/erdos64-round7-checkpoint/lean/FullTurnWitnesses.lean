import FullTurnPatchBridge

/-! Small explicit finite witnesses, checked by the Lean kernel and transported
through genuine graph copies.  This file performs no search-oracle inference. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular vertex array with adjacent successive entries is
a cycle copy.  Certificates need only verify these finite local conditions. -/
def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i=j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j=i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj

def opposite233Edges : List (Fin 35 × Fin 35) :=
  [(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),
   (6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(13,34),
   (14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),
   (23,24),(23,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),
   (31,32),(32,33),(33,34)]

/-- The valid simultaneous-middle case with opposite arms and (L,M,c)=(2,3,3). -/
def opposite233Graph : SimpleGraph (Fin 35) :=
  SimpleGraph.fromRel (fun u v => (u,v)∈opposite233Edges)

instance : DecidableRel opposite233Graph.Adj := by
  unfold opposite233Graph
  infer_instance

def opposite233Order : Fin 32 → Fin 35 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,29,28,27,26,25,24,23,30,31,32,33,34,
    13,14,15,16,17,18,19,20]

set_option maxRecDepth 100000 in
theorem opposite233Order_injective : Injective opposite233Order := by decide

set_option maxRecDepth 100000 in
theorem opposite233Order_adjacent : ∀ i : Fin 32,
    opposite233Graph.Adj (opposite233Order i) (opposite233Order (i+1)) := by decide

def opposite233Copy32 : (cycleGraph 32).Copy opposite233Graph :=
  copyOfNext opposite233Graph opposite233Order opposite233Order_injective
    opposite233Order_adjacent

/-- Once a finite classifier supplies this concrete patch embedding, its
explicit C32 witness is an actual C32 in the arbitrary ambient graph. -/
theorem cycle32_of_opposite233_copy {V : Type*} {G : SimpleGraph V}
    (f : opposite233Graph.Copy G) : cycleGraph 32 ⊑ G :=
  ⟨f.comp opposite233Copy32⟩

/-- The witness remains valid when the patch is found in an exact new-cycle
extension.  This explicitly uses the universal old/fresh union bridge. -/
theorem cycle32_of_opposite233_extension {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact)
    (w : opposite233Graph.Copy (extensionGraph H contact)) : cycleGraph 32 ⊑ G :=
  cycle32_of_opposite233_copy ((realizationCopy f E hc).comp w)

#print axioms opposite233Order_injective
#print axioms opposite233Order_adjacent
#print axioms cycle32_of_opposite233_copy
#print axioms cycle32_of_opposite233_extension
end FullTurnCertificate
