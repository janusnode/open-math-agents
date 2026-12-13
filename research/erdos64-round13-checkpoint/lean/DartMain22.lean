import DartContact22

/-!
# Unique two-edge completion and periodic turn signs

First handle unique completion without any turn-sign assumption.
When oriented two-edge paths on shortest cycles are transitive,
a single antipodal configuration transports everywhere. Otherwise
the original configuration and its reverse together suffice.
-/
open SimpleGraph Function
namespace TwentyTwo.Single
variable {V : Type} {G : SimpleGraph V} {f : Ring V → Bool} {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]

theorem unique_power (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (ex : cycleGraph 22 ⊑ G) (u : Unique2 G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨c⟩ := ex
  let A : Face G := ⟨_,goodCopy c⟩
  by_contra no
  by_cases d : Duo G
  · obtain ⟨F,N⟩ := next_duo T hd u d
    obtain ⟨B,h⟩ := N.some_jump u hd hg odd no A
    exact N.impossible hd u (fun X => N.transfer hd u h (d _ _ B.property X.property)) A
  obtain ⟨f,t⟩ := tags T hd d
  have C := t.color T hd
  obtain ⟨F,N⟩ := exists_next T C u
  obtain ⟨B,h⟩ := N.some_jump u hd hg odd no A
  exact N.impossible hd u (N.every hd u T C h) A

theorem periodic_power (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (hb : G.IsBipartite) (ga : Good G a) (C : Coloring G f)
    (period : ∀ b, Good G b → ∀ i : Fin 22, f (atIndex b (i+2))=f (atIndex b i)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases u : Unique2 G
  · exact unique_power T hd hg (Scope.odd_free hb) (makeCycle a ga.inj ga.step) u
  exact Paired.mixed period T hd hg hb ga C u

end TwentyTwo.Single
#print axioms TwentyTwo.Single.unique_power
#print axioms TwentyTwo.Single.periodic_power
