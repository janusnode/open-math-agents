import FiniteGraphHelpers

/-! The exact union of two C12s with their aligned common path 0-1-2-3.
This is a 20-vertex seed, not the larger saturated K4 graph. -/
namespace ThetaThreeSeed20
open SimpleGraph Function Fin.NatCast

def edges : List (ℕ × ℕ) :=
  [(0,1),(0,11),(0,19),(1,2),(2,3),(3,4),(3,12),(4,5),(5,6),
   (6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),
   (15,16),(16,17),(17,18),(18,19)]

abbrev graph := ThetaFiveMissing.natEdgeGraph 20 edges

def aLabels : Fin 12 → Fin 20 := ![0,1,2,3,4,5,6,7,8,9,10,11]
def bLabels : Fin 12 → Fin 20 := ![0,1,2,3,12,13,14,15,16,17,18,19]

def a : (cycleGraph 12).Copy graph :=
  ThetaFiveMissing.copyOfNext (n := 10) graph aLabels (by decide) (by decide)
def b : (cycleGraph 12).Copy graph :=
  ThetaFiveMissing.copyOfNext (n := 10) graph bLabels (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem faces_cover : ∀ v : Fin 20, v ∈ Set.range a ∨ v ∈ Set.range b := by
  decide

set_option maxRecDepth 100000 in
theorem edge_from_faces : ∀ u v : Fin 20, graph.Adj u v →
    (∃ i j : Fin 12, a i=u ∧ a j=v ∧ (cycleGraph 12).Adj i j) ∨
    (∃ i j : Fin 12, b i=u ∧ b j=v ∧ (cycleGraph 12).Adj i j) := by
  decide

def realize {V : Type*} {G : SimpleGraph V} (A B : (cycleGraph 12).Copy G)
    (i : Fin 20) : V :=
  if hi : i.val < 12 then A ⟨i.val,hi⟩ else B ⟨i.val-8,by have := i.isLt; omega⟩

theorem realize_a {V : Type*} {G : SimpleGraph V} (A B : (cycleGraph 12).Copy G)
    (i : Fin 12) : realize A B (a i)=A i := by
  fin_cases i <;> rfl

theorem realize_b {V : Type*} {G : SimpleGraph V} (A B : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val≤3 → A i=B i)
    (i : Fin 12) : realize A B (b i)=B i := by
  fin_cases i
  all_goals first | exact heq _ (by decide) | rfl

theorem realize_injective {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G)
    (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤3)
    (heq : ∀ i : Fin 12, i.val≤3 → A i=B i) :
    Injective (realize A B) := by
  intro i j hij
  by_cases hi : i.val < 12
  · by_cases hj : j.val < 12
    · have hh : A ⟨i.val,hi⟩=A ⟨j.val,hj⟩ := by
        simpa only [realize,dif_pos hi,dif_pos hj] using hij
      have h := A.injective hh
      exact Fin.ext (congrArg (fun z : Fin 12 => z.val) h)
    · have h : A ⟨i.val,hi⟩=B ⟨j.val-8,by have := j.isLt; omega⟩ := by
        simpa only [realize,dif_pos hi,dif_neg hj] using hij
      have hsmall : i.val≤3 := (hmem ⟨i.val,hi⟩).mp ⟨_,h.symm⟩
      have he := heq ⟨i.val,hi⟩ hsmall
      have hindex := congrArg (fun z : Fin 12 => z.val) (B.injective (he.symm.trans h))
      change i.val=j.val-8 at hindex
      have := j.isLt
      omega
  · by_cases hj : j.val < 12
    · have h : A ⟨j.val,hj⟩=B ⟨i.val-8,by have := i.isLt; omega⟩ := by
        simpa only [realize,dif_pos hj,dif_neg hi] using hij.symm
      have hsmall : j.val≤3 := (hmem ⟨j.val,hj⟩).mp ⟨_,h.symm⟩
      have he := heq ⟨j.val,hj⟩ hsmall
      have hindex := congrArg (fun z : Fin 12 => z.val) (B.injective (he.symm.trans h))
      change j.val=i.val-8 at hindex
      have := i.isLt
      omega
    · have hh : B ⟨i.val-8,by have := i.isLt; omega⟩=B ⟨j.val-8,by have := j.isLt; omega⟩ := by
        simpa only [realize,dif_neg hi,dif_neg hj] using hij
      have h := B.injective hh
      have hval := congrArg (fun z : Fin 12 => z.val) h
      change i.val-8=j.val-8 at hval
      apply Fin.ext
      omega

def copyOfClean {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G)
    (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤3)
    (heq : ∀ i : Fin 12, i.val≤3 → A i=B i) : graph.Copy G where
  toHom := {
    toFun := realize A B
    map_rel' := by
      intro u v huv
      rcases edge_from_faces u v huv with ⟨i,j,rfl,rfl,hij⟩ | ⟨i,j,rfl,rfl,hij⟩
      · rw [realize_a,realize_a]
        exact A.toHom.map_rel' hij
      · rw [realize_b A B heq,realize_b A B heq]
        exact B.toHom.map_rel' hij
  }
  injective' := realize_injective A B hmem heq

theorem copy_of_clean_theta_three {V : Type*} {G : SimpleGraph V}
    (h : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) : Nonempty (graph.Copy G) := by
  obtain ⟨A,B,hmem,heq⟩ := h
  exact ⟨copyOfClean A B hmem heq⟩

#print axioms copy_of_clean_theta_three
end ThetaThreeSeed20
