import Switch22
open SimpleGraph
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V}

/-- Transitivity on oriented three-edge paths contained in 22-cycles. -/
def Tri (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2 ∧ g (a 3)=b 3

lemma Tetra.tri (h : Tetra G) : Tri G := by
  intro a b ha hb
  obtain ⟨g,h0,h1,h2,h3,_⟩ := h a b ha hb
  exact ⟨g,h0,h1,h2,h3⟩
end TwentyTwo
