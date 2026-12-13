import Sparse22
/-!
# Shortest-cycle switching at girth 22

With transitivity on five-edge paths occurring on 22-cycles, a repeat
at length four always gives a 32- or 64-cycle. A maximal four-edge
overlap can be transported directly to each required location. If five
edges are repeated, switch again one position later to shorten the
overlap by one. A six-edge repeat is impossible by the counting lemma.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo

variable {V : Type} {G : SimpleGraph V} {a b : Ring V}

def Tetra (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2 ∧
      g (a 3)=b 3 ∧ g (a 4)=b 4

def Unique4 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a 4=b 4 → a=b

def FourSwitch (G : SimpleGraph V) : Prop :=
  ∀ a : Ring V, Good G a → ∃ b, Hub G a b 4

def FiveSwitch (G : SimpleGraph V) : Prop :=
  ∀ a : Ring V, Good G a → ∃ b, Hub G a b 5

lemma Penta.tetra (h : Penta G) : Tetra G := by
  intro a b ga gb
  obtain ⟨g,e0,e1,e2,e3,e4,_⟩ := h a b ga gb
  exact ⟨g,e0,e1,e2,e3,e4⟩

lemma Unique4.five (h : Unique4 G) : Unique5 G :=
  fun a b ga gb e0 e1 e2 e3 e4 _ => h a b ga gb e0 e1 e2 e3 e4

lemma Unique5.six (h : Unique5 G) : Unique6 G :=
  fun a b ga gb e0 e1 e2 e3 e4 e5 _ => h a b ga gb e0 e1 e2 e3 e4 e5

theorem Tetra.switch (T : Tetra G) (U : Unique5 G) (hn : ¬Unique4 G) : FourSwitch G := by
  intro a ga
  unfold Unique4 at hn
  push Not at hn
  obtain ⟨p,q,gp,gq,h0,h1,h2,h3,h4,hne⟩ := hn
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := T _ _ gp ga
  have he (s : Ring V) (gs : Good G s)
      (s0 : a 0=s 0) (s1 : a 1=s 1) (s2 : a 2=s 2) (s3 : a 3=s 3) (s4 : a 4=s 4)
      (h : s≠a) : Hub G a s 4 := by
    refine ⟨ga,gs,s0,s4,?_,fun e => h (U a s ga gs s0 s1 s2 s3 s4 e).symm⟩
    intro e
    have u := U _ _ (ga.atIndex 21) (gs.atIndex 21) e s0 s1 s2 s3 s4
    apply h
    funext i
    simpa [atIndex] using congrFun u.symm (i-21)
  by_cases hp : g ∘ p=a
  · refine ⟨_,he _ (gq.map g) ((congrArg g h0.symm).trans e0).symm
      ((congrArg g h1.symm).trans e1).symm ((congrArg g h2.symm).trans e2).symm
      ((congrArg g h3.symm).trans e3).symm ((congrArg g h4.symm).trans e4).symm ?_⟩
    intro h
    exact hne (funext fun i => g.injective (congrFun (hp.trans h.symm) i))
  · exact ⟨_,he _ (gp.map g) e0.symm e1.symm e2.symm e3.symm e4.symm hp⟩

theorem Penta.switch (T : Penta G) (U : Unique6 G) (hn : ¬Unique5 G) : FiveSwitch G := by
  intro a ga
  unfold Unique5 at hn
  push Not at hn
  obtain ⟨p,q,gp,gq,h0,h1,h2,h3,h4,h5,hne⟩ := hn
  obtain ⟨g,e0,e1,e2,e3,e4,e5⟩ := T _ _ gp ga
  have he (s : Ring V) (gs : Good G s)
      (s0 : a 0=s 0) (s1 : a 1=s 1) (s2 : a 2=s 2) (s3 : a 3=s 3)
      (s4 : a 4=s 4) (s5 : a 5=s 5)
      (h : s≠a) : Hub G a s 5 := by
    refine ⟨ga,gs,s0,s5,?_,fun e => h (U a s ga gs s0 s1 s2 s3 s4 s5 e).symm⟩
    intro e
    have u := U _ _ (ga.atIndex 21) (gs.atIndex 21) e s0 s1 s2 s3 s4 s5
    apply h
    funext i
    simpa [atIndex] using congrFun u.symm (i-21)
  by_cases hp : g ∘ p=a
  · refine ⟨_,he _ (gq.map g) ((congrArg g h0.symm).trans e0).symm
      ((congrArg g h1.symm).trans e1).symm ((congrArg g h2.symm).trans e2).symm
      ((congrArg g h3.symm).trans e3).symm ((congrArg g h4.symm).trans e4).symm
      ((congrArg g h5.symm).trans e5).symm ?_⟩
    intro h
    exact hne (funext fun i => g.injective (congrFun (hp.trans h.symm) i))
  · exact ⟨_,he _ (gp.map g) e0.symm e1.symm e2.symm e3.symm e4.symm e5.symm hp⟩

theorem FiveSwitch.shorten (h : FiveSwitch G) (hg : Girth G) : FourSwitch G := by
  intro a ga
  obtain ⟨b,u⟩ := h _ (ga.atIndex 21)
  obtain ⟨c,v⟩ := h _ u.gb.shift
  refine ⟨c,ga,v.gb,?_,?_,?_,?_⟩
  · exact (u.common hg (by decide) 1 (by decide)).trans v.h0
  · exact u.he.trans (v.common hg (by decide) 4 (by decide))
  · exact fun e => v.before (u.h0.symm.trans e)
  · exact u.after.trans_eq v.he

variable [Fintype V] [DecidableRel G.Adj]

theorem FourSwitch.cycle (h : FourSwitch G) (hd : ∀ t, G.degree t=3)
    (S : Sparse G) (ga : Good G a) : cycleGraph 64 ⊑ G := by
  obtain ⟨b,m⟩ := h _ ga
  obtain ⟨c,l⟩ := h _ ga.wing
  obtain ⟨d,r⟩ := h _ m.gb.wing
  exact S.chain hd m l r (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem Tetra.repeated (T : Tetra G) (hd : ∀ t, G.degree t=3)
    (hg : Girth G) (odd : ¬cycleGraph 23 ⊑ G)
    (U : Unique5 G) (hn : ¬Unique4 G) : cycleGraph 64 ⊑ G := by
  have ex : ∃ a, Good G a := by
    by_contra! h
    exact hn (fun a _ ga => (h a ga).elim)
  exact (T.switch U hn).cycle hd ⟨hg,odd,U.six⟩ ex.choose_spec

theorem Penta.repeated (T : Penta G) (hd : ∀ t, G.degree t=3)
    (hg : Girth G) (odd : ¬cycleGraph 23 ⊑ G)
    (hn : ¬Unique4 G) : cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  right
  by_cases u : Unique5 G
  · exact T.tetra.repeated hd hg odd u hn
  have U := T.unique6 hd hg h32
  have ex : ∃ a, Good G a := by
    by_contra! h
    exact hn (fun a _ ga => (h a ga).elim)
  exact ((T.switch U u).shorten hg).cycle hd ⟨hg,odd,U⟩ ex.choose_spec

end TwentyTwo
#print axioms TwentyTwo.Penta.repeated
#print axioms TwentyTwo.Tetra.repeated
