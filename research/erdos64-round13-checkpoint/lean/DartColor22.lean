import DuoColor22
import G22Fixed
/-!
# Turn signs on an arc-transitive cubic graph

If the automorphisms are not transitive on occurring two-edge paths,
their two orbits distinguish the two ways to turn. Reversing a turn
changes its sign. A symmetry reversing a turn would exchange two
neighbours and fix the third, and a conjugate of it could exchange
the forward neighbours while fixing the incoming edge.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo.Single
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

def Same (G : SimpleGraph V) (a b : Ring V) : Prop :=
  ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2

lemma Same.symm (e : Same G a b) : Same G b a := by
  obtain ⟨g,h0,h1,h2⟩ := e
  exact ⟨g.symm,g.symm_apply_eq.mpr h0.symm,g.symm_apply_eq.mpr h1.symm,
    g.symm_apply_eq.mpr h2.symm⟩

lemma Same.trans (e : Same G a b) (d : Same G b c) : Same G a c := by
  obtain ⟨g,g0,g1,g2⟩ := e
  obtain ⟨h,h0,h1,h2⟩ := d
  exact ⟨g.trans h,(congrArg h g0).trans h0,(congrArg h g1).trans h1,
    (congrArg h g2).trans h2⟩

lemma same_map (g : G ≃g G) (a : Ring V) : Same G a (g ∘ a) :=
  ⟨g,rfl,rfl,rfl⟩

structure Tag (G : SimpleGraph V) (f : Ring V → Bool) : Prop where
  invariant : ∀ {a b : Ring V}, Same G a b → f a=f b
  agree : ∀ {a b : Ring V}, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → (f a=f b ↔ a 2=b 2)

variable {f : Ring V → Bool}

lemma Tag.same (h : Tag G f) (T : Ports.ArcTrans G)
    (ga : Good G a) (gb : Good G b) (he : f a=f b) : Same G a b := by
  obtain ⟨g,e0,e1⟩ := T _ _ _ _ (ga.step 0) (gb.step 0)
  exact ⟨g,e0,e1,(h.agree (ga.map g) gb e0 e1).mp
    ((h.invariant (same_map g _)).symm.trans he)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem tags (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (hp : ¬Duo G) :
    ∃ f, Tag G f := by
  change ¬∀ a b : Ring V, Good G a → Good G b → Same G a b at hp
  push Not at hp
  obtain ⟨p,q,gp,gq,hpq⟩ := hp
  let F (s : Ring V) := decide (Same G p s)
  have inv {s t : Ring V} (e : Same G s t) : F s=F t := by
    have he : Same G p s ↔ Same G p t := ⟨fun d => d.trans e,fun d => d.trans e.symm⟩
    simp [F,he]
  refine ⟨F,inv,?_⟩
  intro a b ga gb e0 e1
  constructor
  · intro h
    by_contra ne
    have aux {s : Ring V} (gs : Good G s) : F s=F a := by
      obtain ⟨g,v0,v1⟩ := T _ _ _ _ (gs.step 0) (ga.step 0)
      have u : G.Adj (a 1) (b 2) := e1.symm ▸ gb.step 1
      have v : G.Adj (a 1) (g (s 2)) := v1 ▸ g.map_rel_iff.mpr (gs.step 1)
      rcases three hd (ga.step 0).symm (ga.step 1) u v
          (ga.inj.ne (by decide)) (by rw [e0]; exact gb.inj.ne (by decide)) ne with t|t|t
      · exact (g.injective.ne (gs.inj.ne (by decide : (2 : Fin 22)≠0)) (t.trans v0.symm)).elim
      · exact inv ⟨g,v0,v1,t⟩
      · exact (inv (s:=s) (t:=b)
          ⟨g,v0.trans e0,v1.trans e1,t⟩).trans h.symm
    have t : F p=F q := (aux gp).trans (aux gq).symm
    have v : Same G p p := ⟨SimpleGraph.Iso.refl,rfl,rfl,rfl⟩
    simp [F,v,hpq] at t
  · intro h
    exact inv ⟨SimpleGraph.Iso.refl,e0,e1,h⟩


def rho (a : Ring V) : Ring V := flip (atIndex a 2)
structure Coloring (G : SimpleGraph V) (f : Ring V → Bool) : Prop
    extends Tag G f where
  flipbit : ∀ {c : Ring V}, Good G c → f (rho c) = !(f c)

lemma transposition (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3)
    {u v w : V} (p : G.Adj v u) (q : G.Adj v w) (ne : u ≠ w)
    (g : G ≃g G) (gv : g v=v) (gu : g u=w) (gw : g w=u) :
    ∃ z : G ≃g G, z u=u ∧ z v=v ∧ z w≠w := by
  obtain ⟨x,hx,nx,mx⟩ := fourth hd p q ne
  have gx : g x=x := by
    have e : G.Adj v (g x) := gv ▸ g.map_rel_iff.mpr hx
    rcases three hd p q hx e ne nx mx with f|f|f
    · exact (mx (g.injective (gw.trans f.symm))).elim
    · exact (nx (g.injective (gu.trans f.symm))).elim
    exact f
  obtain ⟨h,hv,hu⟩ := T _ _ _ _ p hx
  refine ⟨(h.trans g).trans h.symm,h.symm_apply_eq.mpr ?_,h.symm_apply_eq.mpr ?_,?_⟩
  · change g (h u)=h u
    rw [hu,gx]
  · change g (h v)=h v
    rw [hv,gv]
  intro e
  have fixed : g (h w)=h w := h.symm_apply_eq.mp e
  have a : G.Adj v (h w) := hv ▸ h.map_rel_iff.mpr q
  rcases three hd p q hx a ne nx mx with r|r|r
  · rw [r,gu] at fixed
    exact ne fixed.symm
  · rw [r,gw] at fixed
    exact ne fixed
  exact ne (h.injective (hu.trans r.symm))

lemma Tag.color (h : Tag G f) (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) :
    Coloring G f := by
  refine ⟨h,?_⟩
  intro a ga
  suffices f a ≠ f (rho a) by
    cases e : f a <;> cases d : f (rho a) <;> simp_all
  intro eq
  obtain ⟨g,e0,e1,e2⟩ := h.same T ga (ga.atIndex 2).flip eq
  obtain ⟨z,zu,zv,zw⟩ := transposition T hd (ga.step 0).symm (ga.step 1)
    (ga.inj.ne (by decide)) g e1 e0 e2
  exact zw ((h.agree (ga.map z) ga zu zv).mp (h.invariant (same_map z a)).symm)

end TwentyTwo.Single
#print axioms TwentyTwo.Single.Tag.color
