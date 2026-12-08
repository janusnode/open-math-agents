import ThetaPublic
namespace ThetaSixNoFourth
open SimpleGraph Function
open Fin.NatCast
private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))
@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]
private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide
private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩
private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)
theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'
end ThetaSixNoFourth
