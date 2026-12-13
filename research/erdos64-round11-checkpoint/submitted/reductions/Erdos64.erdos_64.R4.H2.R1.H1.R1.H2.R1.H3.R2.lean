import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/- Girth and turn coverage for the cubic bipartite vertex-transitive case.
First eliminate all sufficiently large girths at once. At girth fourteen
split according to the local action on neighbors. -/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R2
open SimpleGraph

/-- No restriction on overlaps among shortest cycles. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite → 46 ≤ G.girth →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The matching case. Every turn occurs, and the choices of the two
remaining neighbors at opposite ends of a matching edge are coupled. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ m : ℕ, 3 ≤ m → m < 14 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 14 ⊑ G →
    (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v →
      ∃ c : Fin 14 → V, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
        c 0 = x ∧ c 1 = u ∧ c 13 = v) →
    (∃ M : V → V, (∀ x, G.Adj x (M x)) ∧ (∀ x, M (M x)=x) ∧
      (∀ g : G ≃g G, ∀ x, M (g x) = g (M x)) ∧
      (∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
        ∃ g : G ≃g G, g x=y ∧ g u=v) ∧
      (∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
        ∀ g : G ≃g G, g x=x → g u=u → g v=v)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- All other girth-fourteen configurations. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ m : ℕ, 3 ≤ m → m < 14 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 14 ⊑ G →
    ((∀ x u v, G.Adj x u → G.Adj x v → u ≠ v →
      ∃ c : Fin 14 → V, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
        c 0 = x ∧ c 1 = u ∧ c 13 = v) → ¬ (∃ M : V → V, (∀ x, G.Adj x (M x)) ∧ (∀ x, M (M x)=x) ∧
      (∀ g : G ≃g G, ∀ x, M (g x) = g (M x)) ∧
      (∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
        ∃ g : G ≃g G, g x=y ∧ g u=v) ∧
      (∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
        ∀ g : G ≃g G, g x=x → g u=u → g v=v))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The bounded range of larger girths still needing a proof. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 12 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    258 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ cycleGraph 14 ⊑ G) → (¬ cycleGraph 32 ⊑ G) →
    ∀ m : ℕ, 18 ≤ m → m < 46 → Even m → m ≠ 32 → G.girth = m →
    (∀ v, ∃ c : (cycleGraph m).Copy G, ∃ i, c i = v) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The two local-action theorems together cover every cubic vertex-transitive
graph of girth fourteen without odd cycles. -/
theorem fourteen (coupled : H2) (other : H3) :
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ m : ℕ, 3 ≤ m → m < 14 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 14 ⊑ G →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  intro V G _ _ hd ht hg odd c14
  by_cases full : (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v →
      ∃ c : Fin 14 → V, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
        c 0 = x ∧ c 1 = u ∧ c 13 = v)
  · by_cases pair : (∃ M : V → V, (∀ x, G.Adj x (M x)) ∧ (∀ x, M (M x)=x) ∧
      (∀ g : G ≃g G, ∀ x, M (g x) = g (M x)) ∧
      (∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
        ∃ g : G ≃g G, g x=y ∧ g u=v) ∧
      (∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
        ∀ g : G ≃g G, g x=x → g u=u → g v=v))
    · exact coupled V G hd ht hg odd c14 full pair
    · exact other V G hd ht hg odd c14 (fun _ => pair)
  · exact other V G hd ht hg odd c14 (fun h => (full h).elim)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H3 := by
  intro high turn rest bounded V G _ _ conn br hd ht bp odd c4 c6 c8 c10 c12 c16 ev lo np nt ni
  by_cases large : 46 ≤ G.girth
  · exact high V G hd ht bp large
  by_cases c32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,c32⟩
  have girth (m : ℕ) (hm : 3 ≤ m) (lt : m < 14) : ¬ cycleGraph m ⊑ G := by
    by_cases ho : m%2=1
    · have h := odd (m/2) (by omega)
      rwa [show 2*(m/2)+1=m by omega] at h
    rcases (show m=4 ∨ m=6 ∨ m=8 ∨ m=10 ∨ m=12 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact c4
    · exact c6
    · exact c8
    · exact c10
    · exact c12
  by_cases c14 : cycleGraph 14 ⊑ G
  · exact fourteen turn rest V G hd ht girth odd c14
  obtain ⟨u⟩ := conn.nonempty
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [hd]; decide)
  have cyclic : ¬ G.IsAcyclic := fun h =>
    br e (isAcyclic_iff_forall_isBridge.mp h (show s(u,w) ∈ G.edgeSet from e))
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  have lower : 3 ≤ G.girth := he.symm ▸ (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have copy : cycleGraph G.girth ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm⟩
  have ne (m : ℕ) (hm : ¬ cycleGraph m ⊑ G) : G.girth ≠ m := fun eq => hm (eq ▸ copy)
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv bp.some
  have even : Even G.girth := he.symm ▸ (c.even_length_iff_congr p).mpr Iff.rfl
  have more : 18 ≤ G.girth := by
    have ge : 14 ≤ G.girth := le_of_not_gt fun h => girth _ lower h copy
    have := ne _ c14
    have := ne _ c16
    obtain ⟨i,hi⟩ := even
    omega
  apply bounded V G conn br hd ht bp odd c4 c6 c8 c10 c12 c16 ev lo np nt ni c14 c32
    G.girth more (by omega) even (ne _ c32) rfl
  intro z
  obtain ⟨C⟩ := copy
  let i : Fin G.girth := ⟨0,by omega⟩
  obtain ⟨f,hf⟩ := ht (C i) z
  exact ⟨f.toCopy.comp C,i,hf⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R2
