import Corona22
/-!
# Three shortest cycles through one vertex

Given three shortest cycles through a vertex, each two agreeing along
a different two-edge branch, at least two pairs agree equally far
along those branches. Transport this fact to any ordered corner.
A two-edge overlap on one side and a two-edge overlap on the other
side must then give a two-edge overlap on the remaining branch too.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V}

structure Leg (G : SimpleGraph V) (a b : Ring V) : Prop where
  good : Good G b
  e : b 0=a 0
  e1 : b 1=a 1
  e2 : b 2=a 2
  ne : b 21≠a 21

structure Corner (G : SimpleGraph V) (a b c : Ring V) : Prop where
  ga : Good G a
  rb : Leg G a b
  lc : Leg G (flip a) c
  one : b 21=c 21
  two : b 20=c 20

lemma FourArc.fill (T : FourArc G) (ga : Good G a) {x p q u v : V}
    (hp : G.Adj u p) (hx : G.Adj p x) (hq : G.Adj x q) (hv : G.Adj q v)
    (nu : u≠x) (np : p≠q) (nx : x≠v) :
    ∃ b, Good G b ∧ b 20=u ∧ b 21=p ∧ b 0=x ∧ b 1=q ∧ b 2=v := by
  let t : ℕ → V := fun i => match i with
    | 0 => u
    | 1 => p
    | 2 => x
    | 3 => q
    | _ => v
  have h : Path G t 4 := by
    constructor
    · intro i hi
      interval_cases i
      · exact hp
      · exact hx
      · exact hq
      · exact hv
    · intro i hi
      have bound : i≤2 := by omega
      interval_cases i
      · exact nu
      · exact np
      · exact nx
  obtain ⟨g,e⟩ := T _ _ (ga.path 4) h
  exact ⟨_,(ga.map g).atIndex 2,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide)⟩

lemma Corner.rot (j : Corner G a b c) : Corner G (flip b) (flip c) a := by
  refine ⟨j.rb.good.flip,⟨j.lc.good.flip,j.lc.e.trans j.rb.e.symm,
    j.one.symm,j.two.symm,?_⟩,⟨j.ga,j.rb.e.symm,j.rb.e1.symm,j.rb.e2.symm,?_⟩,
    j.lc.e1,j.lc.e2⟩
  · change c 1≠b 1
    rw [j.lc.e1,j.rb.e1]
    exact j.ga.inj.ne (by decide)
  · exact j.rb.ne.symm

variable [Fintype V] [DecidableRel G.Adj]

lemma FourArc.ears (T : FourArc G) (hd : ∀ t, G.degree t=3)
    (a : Ring V) (ga : Good G a) : ∃ b, Ear G a 0 b := by
  obtain ⟨x,hx,ux,nx⟩ := fourth hd (ga.step 0) (ga.step 21).symm (ga.inj.ne (by decide))
  obtain ⟨y,hy,uy,ny⟩ := fourth hd (ga.step 1).symm (ga.step 2) (ga.inj.ne (by decide))
  obtain ⟨b,gb,p,q,r,s,t⟩ := T.fill ga hx.symm (ga.step 0) (ga.step 1) hy
    ux.symm (ga.inj.ne (by decide)) uy
  exact ⟨_,(gb.atIndex 1),s,r,q,fun e => ny (e.symm.trans t),fun e => nx (e.symm.trans p)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma AllEars.leg (H : AllEars G) (ga : Good G a) : ∃ b, Leg G a b ∧ b 3≠a 3 := by
  obtain ⟨b,h⟩ := H _ ga
  exact ⟨_,⟨h.good.atIndex 20,h.l,h.m,h.r,h.bot⟩,h.top⟩

lemma Leg.one (h : Leg G a b) (k : Leg G a c) (H : Calm G) (ga : Good G a) :
    b 21=c 21 := by
  apply third_eq H.hd (show G.Adj (a 0) (a 1) from ga.step 0) (ga.step 21).symm _ _ (ga.inj.ne (by decide)) _ h.ne _ k.ne
  · rw [← h.e];exact (h.good.step 21).symm
  · rw [← k.e];exact (k.good.step 21).symm
  · rw [← h.e1];exact h.good.inj.ne (by decide)
  · rw [← k.e1];exact k.good.inj.ne (by decide)

lemma Leg.external (h : Leg G a b) (k : Leg G (flip a) c)
    (H : Calm G) (ga : Good G a) : b 21=c 21 := by
  have z : c 0=a 0 := k.e
  have v : c 1=a 21 := k.e1
  apply third_eq H.hd (show G.Adj (a 0) (a 1) from ga.step 0) (ga.step 21).symm _ _ (ga.inj.ne (by decide)) _ h.ne k.ne _
  · rw [← h.e];exact (h.good.step 21).symm
  · rw [← z];exact (k.good.step 21).symm
  · rw [← h.e1];exact h.good.inj.ne (by decide)
  · rw [← v];exact k.good.inj.ne (by decide)

lemma Leg.compare (h : Leg G a b) (k : Leg G a c)
    (H : Calm G) (ga : Good G a) : b 20=c 20 ↔ (b 3=a 3 ↔ c 3=a 3) := by
  have e := h.one k H ga
  have e0 := h.e.trans k.e.symm
  have e1 := h.e1.trans k.e1.symm
  have e2 := h.e2.trans k.e2.symm
  constructor
  · intro l
    have eq := H.u _ _ (h.good.atIndex 20) (k.good.atIndex 20) l e e0 e1 e2
    rw [show b 3=c 3 from congrFun eq 5]
  intro he
  have e3 : b 3=c 3 := by
    by_cases l : b 3=a 3
    · exact l.trans (he.mp l).symm
    apply third_eq H.hd (show G.Adj (a 2) (a 1) from (ga.step 1).symm) (ga.step 2) _ _ (ga.inj.ne (by decide))
      _ l _ (fun p => l (he.mpr p))
    · rw [← h.e2];exact h.good.step 2
    · rw [← k.e2];exact k.good.step 2
    · rw [← h.e1];exact h.good.inj.ne (by decide)
    · rw [← k.e1];exact k.good.inj.ne (by decide)
  have eq := H.u _ _ (h.good.atIndex 21) (k.good.atIndex 21) e e0 e1 e2 e3
  exact congrFun eq 21

lemma FourArc.corner (T : FourArc G) (H : Calm G) (ga : Good G a) :
    ∃ b c, Corner G a b c := by
  obtain ⟨b,h,_⟩ := (show AllEars G from T.ears H.hd).leg ga
  have bx : G.Adj (b 21) (a 0) := h.e ▸ h.good.step 21
  obtain ⟨c,gc,s,t,u,v,w⟩ := T.fill ga (h.good.step 20) bx (ga.step 21).symm (ga.step 20).symm
    (by rw [← h.e]; exact h.good.inj.ne (by decide)) h.ne (ga.inj.ne (by decide))
  refine ⟨b,c,ga,h,⟨gc,u,v,w,?_⟩,t.symm,s.symm⟩
  change c 21≠a 1
  rw [t,← h.e1]
  exact h.good.inj.ne (by decide)

end TwentyTwo
#print axioms TwentyTwo.FourArc.corner
