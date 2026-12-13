import TwentyTwoScope
/-!
# Transport along an enumeration of the finite vertex set

The finite calculation uses small types. A graph isomorphism transports
the result back to any finite vertex type and gives a cycle in the same
walk language as the original conjecture.
-/
open SimpleGraph
namespace TwentyTwo.Scope
theorem transport (small :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x=3) → (∀ x y, ∃ g : G ≃g G, g x=y) →
    Girth G → G.IsBipartite → (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 22 ⊑ G → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hb : G.IsBipartite) (hg : G.girth = 22) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  classical
  let W := Fin (Fintype.card V)
  let e : W ≃ V := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := Iso.comap e G
  have d (x : W) : H.degree x=3 := (i.degree_eq x).symm.trans (hd _)
  have tr (x y : W) : ∃ g : H ≃g H, g x=y := by
    obtain ⟨g,h⟩ := ht (i x) (i y)
    refine ⟨(i.trans g).trans i.symm,?_⟩
    change i.symm (g (i x))=y
    rw [h,i.symm_apply_apply]
  have b : H.IsBipartite := Colorable.of_hom i.toHom hb
  obtain ⟨low,a⟩ := exact_girth.mp (i.girth_eq.trans hg)
  obtain ⟨k,hk,C⟩ := small _ H d tr low b (odd_free b) a
  have high : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  obtain ⟨v,w,hw,l⟩ := (cycleGraph_isContained_iff high).mp (C.trans i.isContained)
  exact ⟨k,v,w,hk,hw,l⟩
end TwentyTwo.Scope
#print axioms TwentyTwo.Scope.transport
