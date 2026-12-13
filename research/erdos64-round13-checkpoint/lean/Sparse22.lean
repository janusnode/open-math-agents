import TwentyTwoArm
import TwentyTwoFork
/-!
# A chain of four 22-cycles gives a 64-cycle

The three consecutive shared paths must have length summing to twelve.
A six-edge segment determines its 22-cycle, so nonconsecutive faces
separated by one or two edges are automatically disjoint.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

lemma Span.one {u v : V} (h : G.Adj u v) : Span G u v u v 1 := by
  refine ⟨by decide,fun k => if k=0 then u else v,⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    rw [show i=0 by omega]
    exact h
  · intro i hi
    omega

lemma Hub.external (h : Hub G (wing b) a y) (hg : Girth G) (hy : 0<y) (hy' : y ≤ 10) :
    a 0=b 21 ∧ b 0≠a 1 ∧ b 0≠a 21 := by
  have e : b 20=a 1 := h.common hg hy' 1 hy
  exact ⟨h.h0.symm,e ▸ h.ga.inj.ne (by decide : (21:Fin 22) ≠ 1),h.before⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Sparse.cross (S : Sparse G) (hd : ∀ t, G.degree t=3)
    (mid : Hub G b c x) (l : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 10) (hy : 0<y) (hy' : y ≤ 10) :
    Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy hy'
  have e : G.Adj (a 0) (c 0) := by rw [ha,← mid.h0];exact mid.ga.step 21
  have e1 : b 1=c 1 := mid.common S.hg hx' 1 hx
  apply S.apart hd l.gb mid.gb (Span.one e) (by decide)
  · rw [← mid.h0];exact ha1
  · rw [← mid.h0];exact ha19
  · rw [ha,← e1];exact mid.ga.inj.ne (by decide)
  · rw [ha];exact mid.before

theorem Sparse.chain (S : Sparse G) (hd : ∀ t, G.degree t=3)
    (mid : Hub G b c x) (l : Hub G (wing b) a y) (r : Hub G (wing c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=12) (ux : x ≤ 10) (uy : y ≤ 10) (uz : z ≤ 10) : cycleGraph 64 ⊑ G := by
  apply chain64 S.hg mid l r hx hy hz sum ux uy uz
    (S.cross hd mid l hx (by omega) hy (by omega))
    (S.cross hd mid.symm r hx (by omega) hz (by omega)).symm
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
  obtain ⟨hd',hd1,hd19⟩ := r.external S.hg hz (by omega)
  have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 21
  have f : G.Adj (b 0) (d 0) := by rw [mid.h0,hd'];exact (mid.gb.step 21).symm
  have hn : a 0≠d 0 := by rw [ha,hd'];exact mid.before
  exact S.apart hd l.gb r.gb ((Span.one e).append (Span.one f) hn)
    (by decide) ha1 ha19 (by rw [mid.h0];exact hd1) (by rw [mid.h0];exact hd19)

end TwentyTwo
#print axioms TwentyTwo.Sparse.chain
