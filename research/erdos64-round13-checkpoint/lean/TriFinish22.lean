import TriPeriod22
import TriVerify22
import GapSeven22

/-!
# Repeated four-edge paths under transitivity on three-edge paths

The binary tag obstruction makes every shortest-cycle label sequence
periodic with period two. A repeated four-edge path then forces both
a constant and an alternating sequence. Three suitably located copies
of the alternating cycle replace disjoint four-edge paths on a constant
cycle, producing a simple cycle of length 64.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo
open TwentyTwo.Star Triple
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Tri.multiple (T : Tri G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (nt : ¬Tetra G) (nu : ¬Unique4 G) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,h⟩
  by_cases u : cycleGraph 64 ⊑ G
  · exact ⟨6,by decide,u⟩
  obtain ⟨f,t⟩ := Triple.tags T hd nt
  obtain ⟨k,C⟩ := t.color T
  have S : Scene G f k := ⟨C,T,⟨hg,odd 11 (by decide)⟩,hd,h,u⟩
  have P := S.periodic Triple.Cert.all Triple.Cert.no001
  have R : Sparse G := ⟨hg,odd 11 (by decide),P.unique.six⟩
  obtain ⟨a,ha⟩ := S.fours P nu
  obtain ⟨b,p⟩ := ha 0
  obtain ⟨c,q⟩ := ha 5
  obtain ⟨d,r⟩ := ha 11
  have bc := sparse_two R hd p q (d:=1) rfl (by decide) (by decide)
  have cd := sparse_two R hd q r (d:=2) rfl (by decide) (by decide)
  have db := r.seven p R hd odd h rfl
  exact ⟨6,by decide,star64 hg p q r (d:=1) (e:=2) (f:=7) rfl rfl
    (by decide) (by decide) bc (fun i j e => db j i e.symm) cd⟩

end TwentyTwo
#print axioms TwentyTwo.Tri.multiple
