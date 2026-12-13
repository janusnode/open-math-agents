import TriBase22
import Corner22
/-!
# At most two orbits of shortest cycles

Assume every three-edge path occurring on a shortest cycle lies
in one orbit, and each four-edge path has at most one completion.
A three-edge prefix has at most two possible fourth edges. Thus
there are at most two orbits of oriented shortest cycles.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

def Faces (G : SimpleGraph V) (a b : Ring V) : Prop :=
  ∃ g : G ≃g G, ∀ i, g (a i)=b i

lemma Faces.symm (h : Faces G a b) : Faces G b a := by
  obtain ⟨g,e⟩ := h
  exact ⟨g.symm,fun i => g.symm_apply_eq.mpr (e i).symm⟩

lemma Faces.trans (h : Faces G a b) (k : Faces G b c) : Faces G a c := by
  obtain ⟨g,e⟩ := h
  obtain ⟨f,s⟩ := k
  exact ⟨g.trans f,fun i => (congrArg f (e i)).trans (s i)⟩

lemma Faces.shift (h : Faces G a b) : Faces G (shift a) (shift b) := by
  obtain ⟨g,e⟩ := h
  exact ⟨g,fun i => e (i+1)⟩

lemma Faces.unshift (h : Faces G (TwentyTwo.shift a) (TwentyTwo.shift b)) : Faces G a b := by
  obtain ⟨g,e⟩ := h
  exact ⟨g,fun i => by simpa [TwentyTwo.shift] using e (i-1)⟩

structure TwoOrbits (G : SimpleGraph V) : Prop where
  tri : Tri G
  nt : ¬Tetra G
  u : Unique4 G

lemma TwoOrbits.split (h : TwoOrbits G) (ga : Good G a) :
    ∃ b, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ ¬Faces G a b := by
  have ex : ∃ b, Good G b ∧ ¬Faces G a b := by
    by_contra! n
    apply h.nt
    intro s t gs gt
    obtain ⟨g,e⟩ := (n s gs).symm.trans (n t gt)
    exact ⟨g,e 0,e 1,e 2,e 3,e 4⟩
  obtain ⟨b,gb,hb⟩ := ex
  obtain ⟨g,t,u,v,w⟩ := h.tri b a gb ga
  refine ⟨_,gb.map g,t,u,v,w,fun e => hb (e.trans ?_)⟩
  exact ⟨g.symm,fun i => g.symm_apply_eq.mpr rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma TwoOrbits.rigid (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) (g : G ≃g G)
    (e0 : g (a 0)=a 0) (e1 : g (a 1)=a 1) (e2 : g (a 2)=a 2)
    (e3 : g (a 3)=a 3) : g (a 4)=a 4 := by
  obtain ⟨b,gb,b0,b1,b2,b3,n⟩ := h.split ga
  have ne : b 4≠a 4 := by
    intro e
    have w := h.u b a gb ga b0 b1 b2 b3 e
    exact n ⟨SimpleGraph.Iso.refl,fun i => congrFun w.symm i⟩
  by_contra hn
  have m : g (a 4)=b 4 := third_eq hd
    (show G.Adj (a 3) (a 2) from (ga.step 2).symm)
    (show G.Adj (a 3) (a 4) from ga.step 3)
    (e3 ▸ g.map_rel_iff.mpr (ga.step 3)) (b3 ▸ gb.step 3) (ga.inj.ne (by decide))
    (by rw [← e2]; exact g.injective.ne (ga.inj.ne (by decide))) hn
    (by rw [← b2]; exact gb.inj.ne (by decide)) ne
  have eq := h.u _ _ (ga.map g) gb (e0.trans b0.symm) (e1.trans b1.symm)
    (e2.trans b2.symm) (e3.trans b3.symm) m
  exact n ⟨g,fun i => congrFun eq i⟩

lemma TwoOrbits.forward (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) {x : V} (ax : G.Adj (a 3) x) (nx : x≠a 2) :
    ∃ b, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=x := by
  by_cases e : x=a 4
  · exact ⟨a,ga,rfl,rfl,rfl,rfl,e.symm⟩
  obtain ⟨b,gb,b0,b1,b2,b3,n⟩ := h.split ga
  have ne : b 4≠a 4 := by
    intro w
    have eq := h.u b a gb ga b0 b1 b2 b3 w
    exact n ⟨SimpleGraph.Iso.refl,fun i => congrFun eq.symm i⟩
  refine ⟨b,gb,b0,b1,b2,b3,?_⟩
  exact third_eq hd (show G.Adj (a 3) (a 2) from (ga.step 2).symm)
    (show G.Adj (a 3) (a 4) from ga.step 3)
    (b3 ▸ gb.step 3) ax (ga.inj.ne (by decide))
    (by rw [← b2]; exact gb.inj.ne (by decide)) ne nx e

lemma TwoOrbits.pair (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) (gb : Good G b) (gc : Good G c) :
    Faces G a b ∨ Faces G a c ∨ Faces G b c := by
  obtain ⟨g,b0,b1,b2,b3⟩ := h.tri b a gb ga
  obtain ⟨f,c0,c1,c2,c3⟩ := h.tri c a gc ga
  by_cases u : g (b 4)=a 4
  · have e := h.u _ _ (gb.map g) ga b0 b1 b2 b3 u
    exact .inl (Faces.symm ⟨g,fun i => congrFun e i⟩)
  right
  by_cases v : f (c 4)=a 4
  · have e := h.u _ _ (gc.map f) ga c0 c1 c2 c3 v
    exact .inl (Faces.symm ⟨f,fun i => congrFun e i⟩)
  have m : g (b 4)=f (c 4) := third_eq hd
    (show G.Adj (a 3) (a 2) from (ga.step 2).symm)
    (show G.Adj (a 3) (a 4) from ga.step 3)
    (b3 ▸ g.map_rel_iff.mpr (gb.step 3)) (c3 ▸ f.map_rel_iff.mpr (gc.step 3))
    (ga.inj.ne (by decide)) (by rw [← b2];exact g.injective.ne (gb.inj.ne (by decide))) u
    (by rw [← c2];exact f.injective.ne (gc.inj.ne (by decide))) v
  have e := h.u _ _ (gb.map g) (gc.map f) (b0.trans c0.symm) (b1.trans c1.symm)
    (b2.trans c2.symm) (b3.trans c3.symm) m
  exact .inr ⟨g.trans f.symm,fun i => f.symm_apply_eq.mpr (congrFun e i)⟩

lemma TwoOrbits.period (h : TwoOrbits G) (hd : ∀ x, G.degree x=3)
    (ga : Good G a) : Faces G a (atIndex a 2) := by
  have e : atIndex a 2=shift (shift a) := by
    funext i
    simp only [atIndex,shift,add_assoc,show (1:Fin 22)+1=2 by decide]
  rw [e]
  rcases h.pair hd ga ga.shift ga.shift.shift with p|p|p
  · exact p.trans p.shift
  · exact p
  · exact p.unshift.trans p

end TwentyTwo
#print axioms TwentyTwo.TwoOrbits.period
