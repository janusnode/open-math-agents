import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1
import Mathlib

/- A uniform girth bound for the cubic vertex-transitive case of Erdős 64.
The first step covers all sufficiently large girths without a coloring,
order restriction or connectivity assumption. The remaining step keeps
the original restrictions and gives a bounded range of possible girths. -/
namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R2

open SimpleGraph

/-- A power-of-two cycle for finite cubic vertex-transitive graphs
whose shortest cycle has length at least 48. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    48 ≤ G.girth →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The bounded girth range. This places no upper bound on the order. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ cycleGraph 32 ⊑ G) →
    ∀ m : ℕ, 10 ≤ m → m < 48 → m ≠ 16 → m ≠ 32 → G.girth = m →
    (∀ v, ∃ c : (cycleGraph m).Copy G, ∃ i, c i = v) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1.H3 := by
  intro high bounded V G _ _ conn br hd ht nb tri c4 c5 c6 c7 c8 c9 c16 ev lo np nt ni
  by_cases large : 48 ≤ G.girth
  · exact high V G hd ht large
  by_cases c32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,c32⟩
  obtain ⟨u⟩ := conn.nonempty
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [hd]; decide)
  have cyclic : ¬ G.IsAcyclic := fun h =>
    br e (isAcyclic_iff_forall_isBridge.mp h (show s(u,w) ∈ G.edgeSet from e))
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  have lower : 3 ≤ G.girth := he.symm ▸ (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have copy : cycleGraph G.girth ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm⟩
  have c3 : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨C⟩
    exact tri (C 0) (C 1) (C 2)
      (C.toHom.map_rel (by decide : (cycleGraph 3).Adj 0 1))
      (C.toHom.map_rel (by decide : (cycleGraph 3).Adj 1 2))
      (C.toHom.map_rel (by decide : (cycleGraph 3).Adj 2 0))
  have ne (m : ℕ) (hm : ¬ cycleGraph m ⊑ G) : G.girth ≠ m :=
    fun same => hm (same ▸ copy)
  have bound : 10 ≤ G.girth := by
    have := ne _ c3
    have := ne _ c4
    have := ne _ c5
    have := ne _ c6
    have := ne _ c7
    have := ne _ c8
    have := ne _ c9
    omega
  apply bounded V G conn br hd ht nb tri c4 c5 c6 c7 c8 c9 c16 ev lo np nt ni c32
    G.girth bound (by omega) (ne _ c16) (ne _ c32) rfl
  intro z
  obtain ⟨C⟩ := copy
  let i : Fin G.girth := ⟨0,by omega⟩
  obtain ⟨f,hf⟩ := ht (C i) z
  exact ⟨f.toCopy.comp C,i,hf⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R2
