import TwentyTwoMatching
open SimpleGraph Function
open Fin.NatCast
/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace TwentyTwo.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
structure Action (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  ma : ∀ x, G.Adj x (M x)
  inv : ∀ x, M (M x) = x
  equiv : ∀ g : G ≃g G, ∀ x, M (g x)=g (M x)
  nt : ∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
    ∃ g : G ≃g G, g x = y ∧ g u = v

end TwentyTwo.Ports
