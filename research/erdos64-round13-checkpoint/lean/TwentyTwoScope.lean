import TwentyTwoBase
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
/-!
# Translating graph assumptions and conclusions to Mathlib

The excluded lengths and the positive witness at length 22 together
mean girth exactly 22. A bipartite coloring rules out each odd length.
Every positive witness in the dyadic conclusion gives a simple cycle
in the walk API of Mathlib.
-/
open SimpleGraph
namespace TwentyTwo.Scope
variable {V : Type} {G : SimpleGraph V}

theorem exact_girth : G.girth=22 ↔ Girth G ∧ cycleGraph 22 ⊑ G := by
  constructor
  · intro e
    constructor
    · intro n hn hn' h
      obtain ⟨_,_,c,s⟩ := (cycleGraph_isContained_iff hn).mp h
      exact (not_lt_of_ge (e.symm.le.trans ((girth_le_length c).trans s.le))) hn'
    · obtain ⟨a,w,hw,h⟩ := exists_girth_eq_length.mpr
        (show ¬G.IsAcyclic by intro t;have z := t.girth_eq_zero;omega)
      exact (cycleGraph_isContained_iff (by decide : 2<22)).mpr ⟨a,w,hw,h.symm.trans e⟩
  · rintro ⟨hg,h⟩
    obtain ⟨_,_,c,s⟩ := (cycleGraph_isContained_iff (by decide : 2<22)).mp h
    have hi := (girth_le_length c).trans s.le
    have ac : ¬G.IsAcyclic := fun z => z _ c
    obtain ⟨a,w,hw,e⟩ := exists_girth_eq_length.mpr ac
    apply le_antisymm hi
    rw [e]
    exact le_of_not_gt fun low => hg _ hw.three_le_length low
      ((cycleGraph_isContained_iff hw.three_le_length).mpr ⟨a,w,hw,rfl⟩)

theorem odd_free (h : G.IsBipartite) (m : ℕ) (hm : 1 ≤ m) :
    ¬cycleGraph (2*m+1) ⊑ G := by
  rintro ⟨c⟩
  have b : (cycleGraph (2*m+1)).IsBipartite := Colorable.of_hom c.toHom h
  have a := chromaticNumber_le_two_iff_isBipartite.mpr b
  rw [chromaticNumber_cycleGraph_of_odd _ (by omega) ⟨m,rfl⟩] at a
  norm_num at a

theorem as_walk (h : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ (k : ℕ) (x : V) (w : G.Walk x x), 2 ≤ k ∧ w.IsCycle ∧ w.length=2^k := by
  obtain ⟨k,hk,c⟩ := h
  have ht : 2<2^k := lt_of_lt_of_le (by decide : 2<2^2)
    (Nat.pow_le_pow_right (by decide : 0<2) hk)
  obtain ⟨x,w,e,n⟩ := (cycleGraph_isContained_iff ht).mp c
  exact ⟨k,x,w,hk,e,n⟩

end TwentyTwo.Scope
#print axioms TwentyTwo.Scope.exact_girth
#print axioms TwentyTwo.Scope.odd_free
#print axioms TwentyTwo.Scope.as_walk
