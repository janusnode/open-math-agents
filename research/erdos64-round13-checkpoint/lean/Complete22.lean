import Arc22
import G22End
import Coupled22
import Universe22
import G22Split

/-!
# A dyadic cycle in finite cubic vertex-transitive bipartite graphs of girth 22

All conclusions use simple cycles. No connectivity, planarity or bound
on the number of vertices is assumed. This settles only the indicated
special case of Erdős Problem 64.
-/
open SimpleGraph
namespace TwentyTwo

theorem small (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hg : Girth G) (hb : G.IsBipartite)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (ex : cycleGraph 22 ⊑ G) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨a⟩ := ex
  rcases Ports.cases hd ht hg (a 0) with L|⟨M,S⟩|T
  · exact L.solved hd hg odd a
  · exact Framed.matching_power S odd a
  exact arc_power T hd hg hb a

theorem girth_twenty_two (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hb : G.IsBipartite) (hg : G.girth=22) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length=2^k :=
  Scope.transport small V G hd ht hb hg

/-- Moving one cycle around by automorphisms gives the same length at every vertex. -/
theorem cycles_through_all {V : Type*} {G : SimpleGraph V} {k : ℕ} {x : V}
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : G.girth=22)
    {c : G.Walk x x} (hc : c.IsCycle) (hl : c.length=2^k) :
    5 ≤ k ∧ ∀ y : V, ∃ w : G.Walk y y, w.IsCycle ∧ w.length=2^k := by
  constructor
  · have lb := girth_le_length hc
    rw [hg,hl] at lb
    by_contra! low
    have up : 2^k ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro y
  obtain ⟨g,rfl⟩ := ht x y
  exact ⟨c.map g.toHom, (Walk.isCycle_map_iff_of_injective (f := g.toHom) g.injective).mpr hc,
    (Walk.length_map _ _).trans hl⟩

theorem common_length (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hb : G.IsBipartite) (hg : G.girth=22) :
    ∃ k : ℕ, 5 ≤ k ∧ ∀ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=2^k := by
  obtain ⟨k,x,c,_,hc,hl⟩ := girth_twenty_two V G hd ht hb hg
  exact ⟨k,cycles_through_all ht hg hc hl⟩

end TwentyTwo
#print axioms TwentyTwo.small
#print axioms TwentyTwo.girth_twenty_two
#print axioms TwentyTwo.common_length
