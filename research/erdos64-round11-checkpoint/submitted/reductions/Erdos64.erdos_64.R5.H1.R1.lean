import OMAReductions.R_Erdos64_erdos_64_R5
import Mathlib

/- A structural reduction for the cubic branch of Erdős 64, by @janusnode.
The first two statements concern arbitrary finite cubic graphs. The residual
nonbipartite problem retains all the independent set expansion assumptions. -/
namespace OMA.R_Erdos64_erdos_64_R5_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- Obstruction to balancing the incidence matrix of shortest cycles. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    (39 ≤ G.girth → ∃ p : V → ℝ, 0 < ∑ x, p x ∧
      ∀ C : (cycleGraph G.girth).Copy G, ∑ i, p (C i) ≤ 0)

/-- Concentration of shortest cycles, a bound on overlap per edge,
and vertices missing every shortest cycle even at positive distance. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    (∀ m : ℕ, (160 ≤ G.girth ∧ m = 2^(G.girth/4)) ∨
      (48 ≤ G.girth ∧ 450*(G.girth/2)^3 * (G.girth*(m+1)) + 16*(G.girth/2+1) < 2^(G.girth/2-3)) →
      ∃ A B : Finset V, Disjoint A B ∧ m * B.card < A.card ∧
        ∀ C : (cycleGraph G.girth).Copy G, (∃ x ∈ A, x ∈ Set.range C) →
          ∃ y ∈ B, y ∈ Set.range C) ∧
    (1200 ≤ G.girth → ∀ x y, G.Adj x y → ∀ F : Finset (Set V),
      (∀ A ∈ F, x ∈ A ∧ y ∈ A ∧ ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A) →
      F.card ≤ 2^(G.girth/2-(G.girth/2-600)/200)) ∧
    (23600 ≤ G.girth → ∃ x, ∀ C : (cycleGraph G.girth).Copy G, x ∉ Set.range C) ∧
    (∀ r : ℕ, 400*r+800*Nat.clog 2 (G.girth/2)+4200 ≤ G.girth/2 →
      ∃ x, ∀ y, G.Reachable x y → G.dist x y ≤ r →
        ∀ C : (cycleGraph G.girth).Copy G, y ∉ Set.range C)

/-- Remaining graphs with independent set expansion and girth restrictions. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, G.degree v = 3) → ¬ G.IsBipartite →
    (∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → 2 ≤ S.card → 2*S.card < n →
      S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card) →
    (39 ≤ G.girth → ∃ p : Fin n → ℝ, 0 < ∑ x, p x ∧
      ∀ C : (cycleGraph G.girth).Copy G, ∑ i, p (C i) ≤ 0) →
    (∀ m : ℕ, (160 ≤ G.girth ∧ m = 2^(G.girth/4)) ∨
      (48 ≤ G.girth ∧ 450*(G.girth/2)^3 * (G.girth*(m+1)) + 16*(G.girth/2+1) < 2^(G.girth/2-3)) →
      ∃ A B : Finset (Fin n), Disjoint A B ∧ m * B.card < A.card ∧
        ∀ C : (cycleGraph G.girth).Copy G, (∃ x ∈ A, x ∈ Set.range C) →
          ∃ y ∈ B, y ∈ Set.range C) →
    (1200 ≤ G.girth → ∀ x y, G.Adj x y → ∀ F : Finset (Set (Fin n)),
      (∀ A ∈ F, x ∈ A ∧ y ∈ A ∧ ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A) →
      F.card ≤ 2^(G.girth/2-(G.girth/2-600)/200)) →
    (23600 ≤ G.girth → ∃ x, ∀ C : (cycleGraph G.girth).Copy G, x ∉ Set.range C) →
    (∀ r : ℕ, 400*r+800*Nat.clog 2 (G.girth/2)+4200 ≤ G.girth/2 →
      ∃ x, ∀ y, G.Reachable x y → G.dist x y ≤ r →
        ∀ C : (cycleGraph G.girth).Copy G, y ∉ Set.range C) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R5.H1 := by
  intro price structureLemma remaining n G hd nb exp
  by_contra no
  obtain ⟨hit,edge,miss,ball⟩ := structureLemma _ G hd no
  exact no (remaining n G hd nb exp (price _ G hd no) hit edge miss ball)

end OMA.R_Erdos64_erdos_64_R5_H1_R1
