import Mathlib

namespace ShortDetourCycle
open SimpleGraph

/-- A detour avoiding an edge gives a cycle through that edge, without adding
vertices or increasing the detour length. -/
theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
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

/-- In a bipartite graph of girth at least twelve, a detour of at most twelve
edges forces a dodecagon through the avoided edge. -/
theorem cycle12_through_edge_of_short_detour {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (hlen : p.length ≤ 12) (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length = 12 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  obtain ⟨q, hq, hlenq, he, hs⟩ := cycle_through_edge_of_detour hxy p havoid
  have hlo := hmin x q hq
  have hp := two_colorable_iff_forall_loop_even.mp hbip x q
  obtain ⟨n, hn⟩ := hp
  exact ⟨q, hq, by omega, he, hs⟩

#print axioms cycle12_through_edge_of_short_detour
end ShortDetourCycle
