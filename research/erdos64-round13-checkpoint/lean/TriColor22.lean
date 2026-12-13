import TriFork22
/-!
# The two orbits of four-edge paths

All paths considered here are subpaths of 22-cycles. If automorphisms
are transitive on the three-edge paths but fail to be transitive on
the four-edge paths, there are exactly two orbits of the latter.
At any given three-edge prefix, the orbit of the extension records
precisely which of the two forward neighbours was used.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo.Triple
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

def Same (G : SimpleGraph V) (a b : Ring V) : Prop :=
  ∃ g : G ≃g G, g (a 0)=b 0 ∧ g (a 1)=b 1 ∧ g (a 2)=b 2 ∧ g (a 3)=b 3 ∧ g (a 4)=b 4

lemma Same.symm (e : Same G a b) : Same G b a := by
  obtain ⟨g,h0,h1,h2,h3,h4⟩ := e
  exact ⟨g.symm,g.symm_apply_eq.mpr h0.symm,g.symm_apply_eq.mpr h1.symm,
    g.symm_apply_eq.mpr h2.symm,g.symm_apply_eq.mpr h3.symm,
    g.symm_apply_eq.mpr h4.symm⟩

lemma Same.trans (e : Same G a b) (d : Same G b c) : Same G a c := by
  obtain ⟨g,g0,g1,g2,g3,g4⟩ := e
  obtain ⟨h,h0,h1,h2,h3,h4⟩ := d
  exact ⟨g.trans h,(congrArg h g0).trans h0,(congrArg h g1).trans h1,
    (congrArg h g2).trans h2,(congrArg h g3).trans h3,
    (congrArg h g4).trans h4⟩

lemma same_map (g : G ≃g G) (a : Ring V) : Same G a (g ∘ a) :=
  ⟨g,rfl,rfl,rfl,rfl,rfl⟩

structure Tag (G : SimpleGraph V) (f : Ring V → Bool) : Prop where
  invariant : ∀ {a b : Ring V}, Same G a b → f a=f b
  agree : ∀ {a b : Ring V}, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → (f a=f b ↔ a 4=b 4)

variable {f : Ring V → Bool}

lemma Tag.same (h : Tag G f) (T : Tri G)
    (ga : Good G a) (gb : Good G b) (he : f a=f b) : Same G a b := by
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ ga gb
  exact ⟨g,e0,e1,e2,e3,(h.agree (ga.map g) gb e0 e1 e2 e3).mp
    ((h.invariant (same_map g _)).symm.trans he)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem tags (T : Tri G) (hd : ∀ x, G.degree x=3) (hp : ¬Tetra G) :
    ∃ f, Tag G f := by
  change ¬∀ a b : Ring V, Good G a → Good G b → Same G a b at hp
  push Not at hp
  obtain ⟨p,q,gp,gq,hpq⟩ := hp
  let F (s : Ring V) := decide (Same G p s)
  have inv {s t : Ring V} (e : Same G s t) : F s=F t := by
    have he : Same G p s ↔ Same G p t := ⟨fun d => d.trans e,fun d => d.trans e.symm⟩
    simp [F,he]
  refine ⟨F,inv,?_⟩
  intro a b ga gb e0 e1 e2 e3
  constructor
  · intro h
    by_contra ne
    have aux {s : Ring V} (gs : Good G s) : F s=F a := by
      obtain ⟨g,v0,v1,v2,v3⟩ := T _ _ gs ga
      have u : G.Adj (a 3) (b 4) := e3.symm ▸ gb.step 3
      have v : G.Adj (a 3) (g (s 4)) := v3 ▸ g.map_rel_iff.mpr (gs.step 3)
      rcases three hd (ga.step 2).symm (ga.step 3) u v
          (ga.inj.ne (by decide)) (by rw [e2]; exact gb.inj.ne (by decide)) ne with t|t|t
      · exact (g.injective.ne (gs.inj.ne (by decide : (4 : Fin 22)≠2)) (t.trans v2.symm)).elim
      · exact inv ⟨g,v0,v1,v2,v3,t⟩
      · exact (inv (s:=s) (t:=b)
          ⟨g,v0.trans e0,v1.trans e1,v2.trans e2,v3.trans e3,t⟩).trans h.symm
    have t : F p=F q := (aux gp).trans (aux gq).symm
    have v : Same G p p := ⟨SimpleGraph.Iso.refl,rfl,rfl,rfl,rfl,rfl⟩
    simp [F,v,hpq] at t
  · intro h
    exact inv ⟨SimpleGraph.Iso.refl,e0,e1,e2,e3,h⟩

end TwentyTwo.Triple
#print axioms TwentyTwo.Triple.tags
