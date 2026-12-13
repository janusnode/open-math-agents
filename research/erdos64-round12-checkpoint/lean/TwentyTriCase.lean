import TwentyArm
import TwentyFork
/-!
# Three-arc symmetry with a repeated three-edge path

At any occurring ordered three-edge path we have both continuations.
Two successive switches produce the middle overlap of length two.
The two length-three switches at the adjacent exterior edges complete
the 64-cycle configuration.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

lemma Span.one {u v : V} (h : G.Adj u v) : Span G u v u v 1 := by
  refine ⟨by decide,fun k => if k=0 then u else v,⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    rw [show i=0 by omega]
    exact h
  · intro i hi
    omega

lemma Hub.external (h : Hub G (wing b) a y) (hg : Girth G) (hy : 0<y) (hy' : y ≤ 9) :
    a 0=b 19 ∧ b 0≠a 1 ∧ b 0≠a 19 := by
  have e : b 18=a 1 := h.common hg hy' 1 hy
  exact ⟨h.h0.symm,e ▸ h.ga.inj.ne (by decide : (19:Fin 20) ≠ 1),h.before⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Sparse.cross (S : Sparse G) (hd : ∀ t, G.degree t=3)
    (mid : Hub G b c x) (l : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 9) (hy : 0<y) (hy' : y ≤ 9) :
    Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy hy'
  have e : G.Adj (a 0) (c 0) := by rw [ha,← mid.h0];exact mid.ga.step 19
  have e1 : b 1=c 1 := mid.common S.hg hx' 1 hx
  apply S.apart hd l.gb mid.gb (Span.one e) (by decide)
  · rw [← mid.h0];exact ha1
  · rw [← mid.h0];exact ha19
  · rw [ha,← e1];exact mid.ga.inj.ne (by decide)
  · rw [ha];exact mid.before

theorem Sparse.chain (S : Sparse G) (hd : ∀ t, G.degree t=3)
    (mid : Hub G b c x) (l : Hub G (wing b) a y) (r : Hub G (wing c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8) : cycleGraph 64 ⊑ G := by
  apply chain64 S.hg mid l r hx hy hz sum
    (S.cross hd mid l hx (by omega) hy (by omega))
    (S.cross hd mid.symm r hx (by omega) hz (by omega)).symm
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
  obtain ⟨hd',hd1,hd19⟩ := r.external S.hg hz (by omega)
  have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 19
  have f : G.Adj (b 0) (d 0) := by rw [mid.h0,hd'];exact (mid.gb.step 19).symm
  have hn : a 0≠d 0 := by rw [ha,hd'];exact mid.before
  exact S.apart hd l.gb r.gb ((Span.one e).append (Span.one f) hn)
    (by decide) ha1 ha19 (by rw [mid.h0];exact hd1) (by rw [mid.h0];exact hd19)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Tri.switch (T : Tri G) (U : Unique4 G) (hn : ¬Unique3 G)
    (ga : Good G a) : ∃ b, Hub G a b 3 := by
  unfold Unique3 at hn
  push Not at hn
  obtain ⟨p,q,gp,gq,h0,h1,h2,h3,hne⟩ := hn
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ gp ga
  have he (s : Ring V) (gs : Good G s)
      (s0 : a 0=s 0) (s1 : a 1=s 1) (s2 : a 2=s 2) (s3 : a 3=s 3)
      (h : s≠a) : Hub G a s 3 := by
    refine ⟨ga,gs,s0,s3,?_,fun e => h (U a s ga gs s0 s1 s2 s3 e).symm⟩
    intro e
    have u := U _ _ (ga.atIndex 19) (gs.atIndex 19) e s0 s1 s2 s3
    apply h
    funext i
    simpa [atIndex] using congrFun u.symm (i-19)
  by_cases hp : g ∘ p=a
  · refine ⟨_,he _ (gq.map g) ((congrArg g h0.symm).trans e0).symm
      ((congrArg g h1.symm).trans e1).symm ((congrArg g h2.symm).trans e2).symm
      ((congrArg g h3.symm).trans e3).symm ?_⟩
    intro h
    exact hne (funext fun i => g.injective (congrFun (hp.trans h.symm) i))
  · exact ⟨_,he _ (gp.map g) e0.symm e1.symm e2.symm e3.symm hp⟩

theorem Tri.high (T : Tri G) (hd : ∀ t, G.degree t=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (hn : ¬Unique3 G) : cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inl h32
  right
  have U := T.unique4 hd hg h32
  have S : Sparse G := ⟨hg,odd,U⟩
  have ex : ∃ p, Good G p := by
    by_contra! h
    exact hn (fun a _ ga => (h a ga).elim)
  obtain ⟨p,gp⟩ := ex
  obtain ⟨q,l⟩ := T.switch U hn gp
  obtain ⟨c,r⟩ := T.switch U hn l.gb.shift
  have mid : Hub G (shift p) c 2 := by
    have first : p 1=q 1 := l.common hg (by decide) 1 (by decide)
    refine ⟨gp.shift,r.gb,first.trans r.h0,l.he.trans ?_,?_,?_⟩
    · exact r.common hg (by decide) 2 (by decide)
    · exact fun e => r.before (l.h0.symm.trans e)
    · exact l.after.trans_eq r.he
  obtain ⟨a,ha⟩ := T.switch U hn mid.ga.wing
  obtain ⟨d,hc⟩ := T.switch U hn mid.gb.wing
  exact S.chain hd mid ha hc (by decide) (by decide) (by decide) (by decide)

end Twenty
#print axioms Twenty.Tri.high
