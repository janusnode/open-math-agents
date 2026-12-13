import TriFace22
/-!
# Even rotations and reflections under three-edge transitivity

A three-edge stabilizer fixes the next edge in the two-orbit case.
Reverse a three-edge segment across the central vertex. The resulting
automorphism fixes the third branch, and its square fixes both
children on that branch. Rigidity along an ear then forces reversal
of the whole cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma TwoOrbits.split' (h : TwoOrbits G) (ga : Good G a) :
    ∃ b, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4≠a 4 := by
  obtain ⟨b,gb,w,x,y,z,n⟩ := h.split ga
  refine ⟨b,gb,w,x,y,z,fun e => ?_⟩
  exact n ⟨SimpleGraph.Iso.refl,fun i => congrFun (h.u b a gb ga w x y z e).symm i⟩

lemma TwoOrbits.ears (h : TwoOrbits G) (a : Ring V) (ga : Good G a) :
    ∃ b, Ear G a 0 b := by
  obtain ⟨b,gb,b0,b1,b2,b3,b4⟩ := h.split' (ga.atIndex 3).flip
  obtain ⟨c,gc,c0,c1,c2,c3,c4⟩ := h.split' (gb.atIndex 4).flip
  refine ⟨_,(gc.atIndex 3),c3.trans b1,c2.trans b2,c1.trans b3,?_,?_⟩
  · exact fun e => c4 (e.trans b0.symm)
  · exact fun e => b4 (c0.symm.trans e)

variable [Fintype V] [DecidableRel G.Adj]

private lemma square (hd : ∀ x, G.degree x=3) (g : G ≃g G) {x y z : V}
    (gx : g x=x) (gy : g y=y) (xy : G.Adj x y) (xz : G.Adj x z) (ne : y≠z) :
    g (g z)=z := by
  by_cases h : g z=z
  · rw [h,h]
  have m : G.Adj x (g z) := gx ▸ g.map_rel_iff.mpr xz
  have n : G.Adj x (g (g z)) := gx ▸ g.map_rel_iff.mpr m
  have u : y≠g z := by rw [← gy]; exact g.injective.ne ne
  rcases three hd xy xz m n ne u (Ne.symm h) with e|e|e
  · exact (u (g.injective (gy.trans e.symm))).elim
  · exact e
  · exact (h (g.injective e)).elim

lemma TwoOrbits.reflect (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) : Faces G a (flip a) := by
  obtain ⟨g,l,m,c,r⟩ := h.tri _ _ (ga.atIndex 20) (ga.flip.atIndex 20)
  change g (a 20)=a 2 at l
  change g (a 21)=a 1 at m
  change g (a 0)=a 0 at c
  change g (a 1)=a 21 at r
  obtain ⟨b,e⟩ := h.ears _ ga
  have ul : b 20=a 0 := e.l
  have um : b 21=a 1 := e.m
  have ur : b 0=a 2 := e.r
  have uv : G.Adj (a 0) (b 19) := e.leftAdj
  have ux : b 19≠a 1 := e.bot'
  have uy : b 19≠a 21 := e.bot
  have z : g (b 19)=b 19 := third_eq hd
    (show G.Adj (a 0) (a 1) from ga.step 0) (ga.step 21).symm
    (c ▸ g.map_rel_iff.mpr uv) uv (ga.inj.ne (by decide))
    (by rw [← m];exact g.injective.ne uy) (by rw [← r];exact g.injective.ne ux) ux uy
  have v : g (b 20)=b 20 := by rw [ul,c]
  have w : g (g (b 18))=b 18 := square hd g z v (e.good.step 19)
    (e.good.step 18).symm (e.good.inj.ne (by decide))
  have t : g (g (b 21))=b 21 := by rw [um,r,m]
  have d : g (g (b 0))=b 0 := h.rigid hd (e.good.atIndex 18) (g.trans g)
    w ((congrArg g z).trans z) ((congrArg g v).trans v) t
  rw [ur] at d
  have q : g (a 2)=a 20 := g.injective (d.trans l.symm)
  have eq := h.u _ _ ((ga.map g).atIndex 20) (ga.flip.atIndex 20) l m c r q
  exact ⟨g,fun i => by simpa [atIndex] using congrFun eq (i-20)⟩

lemma TwoOrbits.axes (h : TwoOrbits G) (hd : ∀ x, G.degree x=3) : Axes G := by
  intro a ga s hs
  obtain ⟨g,e⟩ := h.period hd ga
  have z (n : ℕ) : ∃ f : G ≃g G, ∀ j, f (a j)=a (j+↑(n*2:ℕ)) := by
    induction n with
    | zero => exact ⟨SimpleGraph.Iso.refl,fun j => by simp⟩
    | succ n ih =>
      obtain ⟨f,t⟩ := ih
      refine ⟨f.trans g,fun j => ?_⟩
      change g (f (a j))=_
      rw [t,e,Nat.succ_mul,Nat.cast_add,Nat.cast_ofNat,← add_assoc]
      rfl
  obtain ⟨f,u⟩ := z (s.val/2)
  rw [show s.val/2*2=s.val by omega,Fin.cast_val_eq_self] at u
  obtain ⟨r,v⟩ := h.reflect hd ga
  refine ⟨⟨f,u⟩,⟨r.trans f,fun j => ?_⟩⟩
  change f (r (a j))=_
  rw [v]
  unfold flip
  rw [u,sub_eq_neg_add]

lemma TwoOrbits.leg (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) (rb : Leg G a b) (ne : b 3≠a 3) : Faces G a b := by
  obtain ⟨g,e0,e1,e2,e3⟩ := h.tri _ _ ga rb.good
  have g0 := e0.trans rb.e
  have g1 := e1.trans rb.e1
  have g2 := e2.trans rb.e2
  have n : g (a 21)≠a 21 := by
    intro e
    exact ne (e3.symm.trans (h.rigid hd (ga.atIndex 21) g e g0 g1 g2))
  have m : g (a 21)=b 21 := third_eq hd
    (show G.Adj (a 0) (a 1) from ga.step 0) (ga.step 21).symm
    (g0 ▸ g.map_rel_iff.mpr (ga.step 21).symm)
    (rb.e ▸ (rb.good.step 21).symm) (ga.inj.ne (by decide))
    (by rw [← g1];exact g.injective.ne (ga.inj.ne (by decide))) n
    (by rw [← rb.e1];exact rb.good.inj.ne (by decide)) rb.ne
  have eq := h.u _ _ ((ga.map g).atIndex 21) (rb.good.atIndex 21) m e0 e1 e2 e3
  exact ⟨g,fun i => by simpa [atIndex] using congrFun eq (i-21)⟩

end TwentyTwo
#print axioms TwentyTwo.TwoOrbits.axes
#print axioms TwentyTwo.TwoOrbits.leg
