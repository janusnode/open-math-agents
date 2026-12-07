import FullTurnWitnesses
import ThetaPublic

/-! Finite edge-list witness semantics. Every successful finite witness is
transported through an injective realization of the active endpoint labels. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def Vertices (es : List (ℕ × ℕ)) : Set ℕ :=
  {z | ∃ e ∈ es, z = e.1 ∨ z = e.2}

theorem vertices_subset_of_endpoints {es : List (ℕ × ℕ)} {active : Set ℕ}
    (h : ∀ u v, (u,v) ∈ es → u ∈ active ∧ v ∈ active) :
    Vertices es ⊆ active := by
  rintro z ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv⟩ := h u v he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u,v) ∈ es ∨ (v,u) ∈ es

instance (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (Edge es u v) := by
  unfold Edge
  infer_instance

theorem edge_left_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    u ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inl rfl⟩
  · exact ⟨(v,u),h,Or.inr rfl⟩

theorem edge_right_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    v ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inr rfl⟩
  · exact ⟨(v,u),h,Or.inl rfl⟩

structure EdgeRealization {V : Type*} (es : List (ℕ × ℕ)) (G : SimpleGraph V) where
  labels : ℕ → V
  injective : Set.InjOn labels (Vertices es)
  adjacent : ∀ u v, (u,v) ∈ es → G.Adj (labels u) (labels v)

variable {es : List (ℕ × ℕ)} {V : Type*} {G : SimpleGraph V}
  (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
  (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))

include hadj in
theorem edge_map {u v : ℕ} (h : Edge es u v) : G.Adj (F u) (F v) := by
  rcases h with h | h
  · exact hadj u v h
  · exact (hadj v u h).symm

def codeAt (c : List ℕ) {n : ℕ} (i : Fin n) : ℕ := c.getD i.val 0

def CycleValid (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) : Prop :=
  c.length = n+3 ∧ c.Nodup ∧
    ∀ i : Fin (n+3), Edge es (codeAt c i) (codeAt c (i+1))

instance (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) :
    Decidable (CycleValid es n c) := by
  unfold CycleValid
  infer_instance

theorem cycle_code_mem {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (i : Fin (n+3)) : codeAt c i ∈ Vertices es :=
  edge_left_mem (h.2.2 i)

theorem cycle_code_injective {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    Injective (codeAt c : Fin (n+3) → ℕ) := by
  intro i j hij
  have hi : i.val < c.length := by simpa only [h.1] using i.isLt
  have hj : j.val < c.length := by simpa only [h.1] using j.isLt
  exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij)

def cycleCopy {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    (cycleGraph (n+3)).Copy G :=
  copyOfNext G (fun i => F (codeAt c i))
    (by
      intro i j hij
      apply cycle_code_injective h
      exact hF (cycle_code_mem h i) (cycle_code_mem h j) hij)
    (fun i => edge_map F hadj (h.2.2 i))

include F hF hadj in
theorem cycle_contained {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    cycleGraph (n+3) ⊑ G := ⟨cycleCopy F hF hadj h⟩

include F hF hadj in
theorem false_of_short_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hlen : n+3 < 12)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length) : False := by
  obtain ⟨v,q,hq,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  have := hmin v q hq
  omega

include F hF hadj in
theorem false_of_odd_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hodd : Odd (n+3)) (hbip : G.IsBipartite) : False := by
  obtain ⟨v,q,_,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  obtain ⟨k,hk⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨m,hm⟩ := hodd
  omega

include F hF hadj in
theorem contains16_of_valid {c : List ℕ} (h : CycleValid es 13 c) :
    cycleGraph 16 ⊑ G := cycle_contained F hF hadj h

include F hF hadj in
theorem contains32_of_valid {c : List ℕ} (h : CycleValid es 29 c) :
    cycleGraph 32 ⊑ G := cycle_contained F hF hadj h

def DegreeFourValid (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) : Prop :=
  neighbors.length = 4 ∧ neighbors.Nodup ∧
    ∀ v ∈ neighbors, Edge es center v

instance (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) :
    Decidable (DegreeFourValid es center neighbors) := by
  unfold DegreeFourValid
  infer_instance

include F hF hadj in
theorem false_of_degree_four [Fintype V] [DecidableRel G.Adj]
    {center : ℕ} {neighbors : List ℕ} (h : DegreeFourValid es center neighbors)
    (hdeg : ∀ v, G.degree v ≤ 3) : False := by
  classical
  let N : Finset V := neighbors.toFinset.image F
  have hi : Set.InjOn F (↑neighbors.toFinset : Set ℕ) := by
    intro u hu v hv huv
    apply hF
    · exact edge_right_mem (h.2.2 u (List.mem_toFinset.mp hu))
    · exact edge_right_mem (h.2.2 v (List.mem_toFinset.mp hv))
    · exact huv
  have hcard : N.card = 4 := by
    rw [Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup h.2.1, h.1]
  have hsub : N ⊆ G.neighborFinset (F center) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr
      (edge_map F hadj (h.2.2 u (List.mem_toFinset.mp hu)))
  have hc := Finset.card_le_card hsub
  have hd := hdeg (F center)
  rw [hcard, G.card_neighborFinset_eq_degree] at hc
  omega

def ThetaValid (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) : Prop :=
  CycleValid es 9 a ∧ CycleValid es 9 b ∧
    (∀ i : Fin 12, (∃ j : Fin 12, codeAt a i = codeAt b j) ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → codeAt a i = codeAt b i)

instance (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) :
    Decidable (ThetaValid es l a b) := by
  unfold ThetaValid
  infer_instance

include F hF hadj in
theorem clean_theta_of_valid {l : ℕ} {a b : List ℕ} (h : ThetaValid es l a b) :
    DodecagonTheta.CleanTheta G l := by
  let A := cycleCopy F hF hadj h.1
  let B := cycleCopy F hF hadj h.2.1
  refine ⟨A,B,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨j,hj⟩
      apply (h.2.2.1 i).mp
      refine ⟨j,?_⟩
      exact hF (cycle_code_mem h.1 i) (cycle_code_mem h.2.1 j) hj.symm
    · intro hi
      obtain ⟨j,hj⟩ := (h.2.2.1 i).mpr hi
      exact ⟨j,congrArg F hj.symm⟩
  · intro i hi
    exact congrArg F (h.2.2.2 i hi)

#print axioms cycle_contained
#print axioms false_of_short_cycle
#print axioms false_of_odd_cycle
#print axioms false_of_degree_four
#print axioms clean_theta_of_valid
end FullTurnCertificate
