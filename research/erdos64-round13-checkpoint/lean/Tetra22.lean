import TagPeriod22
/-!
# Four-edge transitivity and multiple completions

Under transitivity on occurring ordered four-edge paths, a four-edge
path belonging to distinct shortest cycles suffices. In the period-two
case six edges determine a shortest cycle. Along an alternating cycle,
shifting one step gives an exact four-edge overlap after transport.
Repeating at both wings of this overlap gives the desired chain.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {f : Ring V → Bool}

def Alternate (f : Ring V → Bool) (a : Ring V) : Prop := f a≠f (shift a)

structure PeriodTag (G : SimpleGraph V) (f : Ring V → Bool) : Prop extends FiveTag G f where
  per : ∀ {a}, Good G a → f a=f (shift (shift a))

lemma PeriodTag.six (h : PeriodTag G f) : Unique6 G := by
  have aux (n : ℕ) (a b : Ring V) (ga : Good G a) (gb : Good G b)
      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2) (h3 : a 3=b 3)
      (h4 : a 4=b 4) (h5 : a 5=b 5) (h6 : a 6=b 6) : a ↑n=b ↑n := by
    induction n generalizing a b with
    | zero => exact h0
    | succ n ih =>
      rw [Nat.cast_succ]
      have e := (h.agree ga gb h0 h1 h2 h3 h4).mpr h5
      have j := (h.agree ga.shift.shift gb.shift.shift h2 h3 h4 h5 h6).mp
        ((h.per ga).symm.trans (e.trans (h.per gb)))
      exact ih _ _ ga.shift gb.shift h1 h2 h3 h4 h5 h6 j
  intro a b ga gb h0 h1 h2 h3 h4 h5 h6
  funext i
  simpa using aux i.val a b ga gb h0 h1 h2 h3 h4 h5 h6

lemma FiveTag.five (h : FiveTag G f) (hc : ∀ a, Good G a → ¬Alternate f a) :
    Unique5 G := by
  have same (d) (gd : Good G d) : f d=f (shift d) := not_ne_iff.mp (hc d gd)
  have aux (n : ℕ) (a b : Ring V) (ga : Good G a) (gb : Good G b)
      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2) (h3 : a 3=b 3)
      (h4 : a 4=b 4) (h5 : a 5=b 5) : a ↑n=b ↑n := by
    induction n generalizing a b with
    | zero => exact h0
    | succ n ih =>
      rw [Nat.cast_succ]
      have e := (h.agree ga gb h0 h1 h2 h3 h4).mpr h5
      have j := (h.agree ga.shift gb.shift h1 h2 h3 h4 h5).mp
        ((same a ga).symm.trans (e.trans (same b gb)))
      exact ih _ _ ga.shift gb.shift h1 h2 h3 h4 h5 j
  intro a b ga gb h0 h1 h2 h3 h4 h5
  funext i
  simpa using aux i.val a b ga gb h0 h1 h2 h3 h4 h5

lemma PeriodTag.rot (h : PeriodTag G f) (ga : Good G a) (ha : Alternate f a)
    (n : ℕ) : Alternate f (atIndex a ↑n) := by
  induction n with
  | zero =>
    have e : atIndex a 0=a := by funext i; simp [atIndex]
    simpa only [Nat.cast_zero,e] using ha
  | succ n ih =>
    have e : atIndex a ↑(n+1)=shift (atIndex a ↑n) := by
      funext i
      simp only [atIndex,shift,Nat.cast_succ,add_assoc,add_comm (1:Fin 22) (↑n:Fin 22)]
    rw [e]
    exact fun t => ih ((h.per (ga.atIndex ↑n)).trans t.symm)

lemma PeriodTag.wing (h : PeriodTag G f) (T : Tetra G) (ga : Good G a)
    (ha : Alternate f a) : Alternate f (wing a) := by
  intro e
  obtain ⟨g,p,q,r,s,t,u⟩ := h.same T ga.wing ga.wing.shift e
  have w : Same G (atIndex a 16) (atIndex a 15) := ⟨g,u,t,s,r,q,p⟩
  have v : shift (atIndex a 15)=atIndex a 16 := by
    funext i
    simp only [atIndex,shift,add_assoc,show (1:Fin 22)+15=16 by decide]
  apply h.rot ga ha 15
  rw [show (↑(15:ℕ) : Fin 22)=15 by decide,v]
  exact (h.invariant w).symm

lemma PeriodTag.prev (h : PeriodTag G f) (ga : Good G a) :
    f (atIndex a 21)=f (shift a) := by
  have e : shift (atIndex a 21)=a := by
    funext i
    simp only [atIndex,shift,add_assoc,show (1:Fin 22)+21=0 by decide,add_zero]
  simpa only [e] using h.per (ga.atIndex 21)

lemma PeriodTag.swap (h : PeriodTag G f) (T : Tetra G) (ga : Good G a) (ha : Alternate f a) :
    ∃ b, Hub G a b 4 ∧ Alternate f b := by
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := T _ _ ga.shift ga
  let b := g ∘ shift a
  have gb : Good G b := ga.shift.map g
  have x : f (shift a)=f b := h.invariant (same_map g _)
  have y : f a=f (shift b) := (h.per ga).trans (h.invariant (same_map g _))
  refine ⟨b,⟨ga,gb,e0.symm,e4.symm,?_,?_⟩,fun r => ha (y.trans (r.symm.trans x.symm))⟩
  · intro t
    have j := (h.agree (ga.atIndex 21) (gb.atIndex 21) t e0.symm e1.symm e2.symm e3.symm).mpr e4.symm
    rw [h.prev ga,h.prev gb] at j
    exact ha (y.trans j.symm)
  · intro t
    exact ha (((h.agree ga gb e0.symm e1.symm e2.symm e3.symm e4.symm).mpr t).trans x.symm)

variable [Fintype V] [DecidableRel G.Adj]

theorem Tetra.multiple (T : Tetra G) (hd : ∀ t, G.degree t=3)
    (hg : Girth G) (odd : ¬cycleGraph 23 ⊑ G)
    (hn : ¬Unique4 G) : cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  by_cases h5 : Penta G
  · exact h5.repeated hd hg odd hn
  right
  obtain ⟨f,u⟩ := T.tags hd h5
  have h : PeriodTag G f := ⟨u,fun ga => u.period T hg h32 ga⟩
  by_cases he : ∃ a, Good G a ∧ Alternate f a
  · obtain ⟨a,ga,ha⟩ := he
    have S : Sparse G := ⟨hg,odd,h.six⟩
    obtain ⟨b,m,hb⟩ := h.swap T ga ha
    obtain ⟨c,l,_⟩ := h.swap T ga.wing (h.wing T ga ha)
    obtain ⟨d,r,_⟩ := h.swap T m.gb.wing (h.wing T m.gb hb)
    exact S.chain hd m l r (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  push Not at he
  exact T.repeated hd hg odd (u.five he) hn

end TwentyTwo
#print axioms TwentyTwo.Tetra.multiple
