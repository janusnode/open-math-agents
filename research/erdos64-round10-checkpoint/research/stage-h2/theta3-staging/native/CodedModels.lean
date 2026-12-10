import FirstTurnNormalization
import CodedH1Goal
import CodedH3Goal
namespace ThetaThreeFirstTurnCoded
open SimpleGraph Function OddContact
def baseEdges : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(1,20),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
def model (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈baseEdges ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
instance (n c : ℕ) : DecidableRel (model n c).Adj := by unfold model; infer_instance
def allCodes : List (ℕ × ℕ) := [(29,0x4dc6da6585d6554040),(28,0x4d26da6585d6554040),(25,0x4d24503d85d6554040),(29,0x2dc6da6585d6554040),(28,0x2ca6da6585d6554040),(25,0x2ca2481d85d6554040)]
def originals : List (ℕ × ℕ) := [(29,0x4dc6da6585d6554040),(28,0x4d26da6585d6554040),(25,0x4d24503d85d6554040)]
def mirrors : List (ℕ × ℕ) := [(29,0x2dc6da6585d6554040),(28,0x2ca6da6585d6554040),(25,0x2ca2481d85d6554040)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj00_box : PLift (∀ u v : Fin 29, (model 29 0x4dc6da6585d6554040).Adj u v ↔ (natEdgeGraph 29 ThetaThreeFirstTurn.Targets.edges00).Adj u v) := ⟨by decide +kernel⟩
theorem graph00 : model 29 0x4dc6da6585d6554040=natEdgeGraph 29 ThetaThreeFirstTurn.Targets.edges00 := by
  ext u v
  exact adj00_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj01_box : PLift (∀ u v : Fin 28, (model 28 0x4d26da6585d6554040).Adj u v ↔ (natEdgeGraph 28 ThetaThreeFirstTurn.Targets.edges01).Adj u v) := ⟨by decide +kernel⟩
theorem graph01 : model 28 0x4d26da6585d6554040=natEdgeGraph 28 ThetaThreeFirstTurn.Targets.edges01 := by
  ext u v
  exact adj01_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj02_box : PLift (∀ u v : Fin 25, (model 25 0x4d24503d85d6554040).Adj u v ↔ (natEdgeGraph 25 ThetaThreeFirstTurn.Targets.edges02).Adj u v) := ⟨by decide +kernel⟩
theorem graph02 : model 25 0x4d24503d85d6554040=natEdgeGraph 25 ThetaThreeFirstTurn.Targets.edges02 := by
  ext u v
  exact adj02_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj03_box : PLift (∀ u v : Fin 29, (model 29 0x2dc6da6585d6554040).Adj u v ↔ (natEdgeGraph 29 ThetaThreeFirstTurn.Targets.edges03).Adj u v) := ⟨by decide +kernel⟩
theorem graph03 : model 29 0x2dc6da6585d6554040=natEdgeGraph 29 ThetaThreeFirstTurn.Targets.edges03 := by
  ext u v
  exact adj03_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj04_box : PLift (∀ u v : Fin 28, (model 28 0x2ca6da6585d6554040).Adj u v ↔ (natEdgeGraph 28 ThetaThreeFirstTurn.Targets.edges04).Adj u v) := ⟨by decide +kernel⟩
theorem graph04 : model 28 0x2ca6da6585d6554040=natEdgeGraph 28 ThetaThreeFirstTurn.Targets.edges04 := by
  ext u v
  exact adj04_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adj05_box : PLift (∀ u v : Fin 25, (model 25 0x2ca2481d85d6554040).Adj u v ↔ (natEdgeGraph 25 ThetaThreeFirstTurn.Targets.edges05).Adj u v) := ⟨by decide +kernel⟩
theorem graph05 : model 25 0x2ca2481d85d6554040=natEdgeGraph 25 ThetaThreeFirstTurn.Targets.edges05 := by
  ext u v
  exact adj05_box.down u v
def swap25 : Fin 25 → Fin 25 := ![0,1,2,3,12,13,14,15,16,17,18,19,4,5,6,7,8,9,10,11,20,21,22,23,24]
def perm25 : Equiv.Perm (Fin 25) where
  toFun := swap25
  invFun := swap25
  left_inv := by decide +kernel
  right_inv := by decide +kernel
def swap28 : Fin 28 → Fin 28 := ![0,1,2,3,12,13,14,15,16,17,18,19,4,5,6,7,8,9,10,11,20,21,22,23,24,25,26,27]
def perm28 : Equiv.Perm (Fin 28) where
  toFun := swap28
  invFun := swap28
  left_inv := by decide +kernel
  right_inv := by decide +kernel
def swap29 : Fin 29 → Fin 29 := ![0,1,2,3,12,13,14,15,16,17,18,19,4,5,6,7,8,9,10,11,20,21,22,23,24,25,26,27,28]
def perm29 : Equiv.Perm (Fin 29) where
  toFun := swap29
  invFun := swap29
  left_inv := by decide +kernel
  right_inv := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def isoAdj0_box : PLift (∀ u v : Fin 29, (model 29 0x2dc6da6585d6554040).Adj (swap29 u) (swap29 v) ↔ (model 29 0x4dc6da6585d6554040).Adj u v) := ⟨by decide +kernel⟩
def iso0 : model 29 0x4dc6da6585d6554040 ≃g model 29 0x2dc6da6585d6554040 where
  toEquiv := perm29
  map_rel_iff' := by intro u v; exact isoAdj0_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def isoAdj1_box : PLift (∀ u v : Fin 28, (model 28 0x2ca6da6585d6554040).Adj (swap28 u) (swap28 v) ↔ (model 28 0x4d26da6585d6554040).Adj u v) := ⟨by decide +kernel⟩
def iso1 : model 28 0x4d26da6585d6554040 ≃g model 28 0x2ca6da6585d6554040 where
  toEquiv := perm28
  map_rel_iff' := by intro u v; exact isoAdj1_box.down u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def isoAdj2_box : PLift (∀ u v : Fin 25, (model 25 0x2ca2481d85d6554040).Adj (swap25 u) (swap25 v) ↔ (model 25 0x4d24503d85d6554040).Adj u v) := ⟨by decide +kernel⟩
def iso2 : model 25 0x4d24503d85d6554040 ≃g model 25 0x2ca2481d85d6554040 where
  toEquiv := perm25
  map_rel_iff' := by intro u v; exact isoAdj2_box.down u v
theorem coded_normalization {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (h5 : ¬CleanThetaData G 5) (hthree : CleanThetaData G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ p∈allCodes, (model p.1 p.2) ⊑ G := by
  rcases ThetaThreeFirstTurn.first_turn_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree with hc | ⟨i,t,ht,hcopy⟩
  · exact Or.inl hc
  · have hm := List.mem_of_getElem? ht
    simp only [ThetaThreeFirstTurn.Targets.targets,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨(29,0x4dc6da6585d6554040),by decide,?_⟩
      change (model 29 0x4dc6da6585d6554040) ⊑ G
      rw [graph00]
      exact hcopy
    · refine Or.inr ⟨(28,0x4d26da6585d6554040),by decide,?_⟩
      change (model 28 0x4d26da6585d6554040) ⊑ G
      rw [graph01]
      exact hcopy
    · refine Or.inr ⟨(25,0x4d24503d85d6554040),by decide,?_⟩
      change (model 25 0x4d24503d85d6554040) ⊑ G
      rw [graph02]
      exact hcopy
    · refine Or.inr ⟨(29,0x2dc6da6585d6554040),by decide,?_⟩
      change (model 29 0x2dc6da6585d6554040) ⊑ G
      rw [graph03]
      exact hcopy
    · refine Or.inr ⟨(28,0x2ca6da6585d6554040),by decide,?_⟩
      change (model 28 0x2ca6da6585d6554040) ⊑ G
      rw [graph04]
      exact hcopy
    · refine Or.inr ⟨(25,0x2ca2481d85d6554040),by decide,?_⟩
      change (model 25 0x2ca2481d85d6554040) ⊑ G
      rw [graph05]
      exact hcopy
theorem solution : Goal := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
  exact coded_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
theorem mirror_transport {V : Type*} {G : SimpleGraph V} :
    (∃ p∈originals, (model p.1 p.2) ⊑ G) ↔ (∃ p∈mirrors, (model p.1 p.2) ⊑ G) := by
  constructor
  · rintro ⟨p,hp,⟨f⟩⟩
    simp only [originals,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(29,0x2dc6da6585d6554040),by decide,⟨f.comp iso0.symm.toCopy⟩⟩
    · exact ⟨(28,0x2ca6da6585d6554040),by decide,⟨f.comp iso1.symm.toCopy⟩⟩
    · exact ⟨(25,0x2ca2481d85d6554040),by decide,⟨f.comp iso2.symm.toCopy⟩⟩
  · rintro ⟨p,hp,⟨f⟩⟩
    simp only [mirrors,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(29,0x4dc6da6585d6554040),by decide,⟨f.comp iso0.toCopy⟩⟩
    · exact ⟨(28,0x4d26da6585d6554040),by decide,⟨f.comp iso1.toCopy⟩⟩
    · exact ⟨(25,0x4d24503d85d6554040),by decide,⟨f.comp iso2.toCopy⟩⟩
theorem mirror_solution : MirrorGoal := by
  intro V G
  exact mirror_transport
#print axioms solution
#print axioms mirror_solution
end ThetaThreeFirstTurnCoded
