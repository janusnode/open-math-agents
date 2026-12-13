import DartColor22
import DialSeed
/-!
# A frame for directed-edge transitivity

On each directed edge entering a vertex, each sign picks a unique
outgoing edge. This follows by transporting one example of each sign.
Since reversal changes the sign, the two turns are inverses. Cubicity
makes either turn a local three-cycle. Every graph automorphism respects
these choices, so word identities holding on one dart hold on all.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
open TwentyTwo.Dial
variable {V : Type} {G : SimpleGraph V} {f : Ring V → Bool} {a b : Ring V}

structure Arrow (G : SimpleGraph V) where
  x : V
  y : V
  edge : G.Adj x y

namespace Arrow
variable {u v : Arrow G}

lemma equal (e : u.x=v.x) (r : u.y=v.y) : u=v := by
  cases u
  cases v
  simp_all

def reverse (u : Arrow G) : Arrow G := ⟨u.y,u.x,u.edge.symm⟩
def image (g : G ≃g G) (u : Arrow G) : Arrow G :=
  ⟨g u.x,g u.y,g.map_rel_iff.mpr u.edge⟩

def Picks (f : Ring V → Bool) (s : Bool) (u v : Arrow G) : Prop :=
  u.x=v.x ∧ ∃ a, Good G a ∧ a 0=u.y ∧ a 1=u.x ∧ a 2=v.y ∧ f a=s

lemma Picks.ne {s : Bool} (h : Picks f s u v) : u.y≠v.y := by
  obtain ⟨_,_,g,r,_,t,_⟩ := h
  rw [← r,← t]
  exact g.inj.ne (by decide)

lemma Picks.inverse {s : Bool} (h : Picks f s u v) (C : Coloring G f) :
    Picks f (!s) v u := by
  obtain ⟨l,a,ga,r,t,z,e⟩ := h
  exact ⟨l.symm,_,(ga.atIndex 2).flip,z,t.trans l,r,(C.flipbit ga).trans (congrArg Bool.not e)⟩

lemma Picks.image {s : Bool} (h : Picks f s u v) (C : Coloring G f) (g : G ≃g G) :
    Picks f s (Arrow.image g u) (Arrow.image g v) := by
  obtain ⟨l,a,ga,r,t,z,e⟩ := h
  exact ⟨congrArg g l,_,ga.map g,congrArg g r,congrArg g t,congrArg g z,
    (C.invariant (same_map g a)).symm.trans e⟩

lemma Picks.unique {s : Bool} {w : Arrow G} (h : Picks f s u v)
    (k : Picks f s u w) (C : Coloring G f) : v=w := by
  obtain ⟨l,a,ga,r,t,z,e⟩ := h
  obtain ⟨m,b,gb,s',q,y,d⟩ := k
  exact equal (l.symm.trans m) (z.symm.trans (((C.agree ga gb (r.trans s'.symm)
    (t.trans q.symm)).mp (e.trans d.symm)).trans y))

lemma Picks.diff {w : Arrow G} (h : Picks f false u v) (k : Picks f true u w)
    (C : Coloring G f) : v.y≠w.y := by
  obtain ⟨_,a,ga,r,t,z,e⟩ := h
  obtain ⟨_,b,gb,s',q,y,d⟩ := k
  intro p
  have eq := (C.agree ga gb (r.trans s'.symm) (t.trans q.symm)).mpr (z.trans (p.trans y.symm))
  exact Bool.false_ne_true (e.symm.trans (eq.trans d))

lemma pick (C : Coloring G f) (T : Ports.ArcTrans G) (nt : ¬Duo G)
    (s : Bool) (u : Arrow G) : ∃ v, Picks f s u v := by
  have ex : ∃ a, Good G a := by
    by_contra! n
    exact nt (fun a _ ga => (n a ga).elim)
  obtain ⟨a,ga⟩ := ex
  have some : ∃ b, Good G b ∧ f b=s := by
    by_cases e : f a=s
    · exact ⟨a,ga,e⟩
    exact ⟨_,(ga.atIndex 2).flip,(C.flipbit ga).trans
      ((by decide : ∀ i j : Bool, i≠j → (!i)=j) _ _ e)⟩
  obtain ⟨b,gb,e⟩ := some
  obtain ⟨g,hx,hy⟩ := T _ _ _ _ (gb.step 0).symm u.edge
  have edge : G.Adj u.x (g (b 2)) := hx ▸ g.map_rel_iff.mpr (gb.step 1)
  exact ⟨⟨_,_,edge⟩,rfl,_,gb.map g,hy,hx,rfl,(C.invariant (same_map g b)).symm.trans e⟩

end Arrow

variable [Fintype V] [DecidableRel G.Adj]

lemma Coloring.frame (C : Coloring G f) (T : Ports.ArcTrans G)
    (hd : ∀ x, G.degree x=3) (nt : ¬Duo G) :
    ∃ R U : Op (Arrow G), Dial.Frame G .dart Arrow.x R U (fun _ => 1) ∧
      (∀ v : Arrow G, v ⬝ᵣ U=v.reverse) ∧
      ∀ s (v : Arrow G), Arrow.Picks f s v (v ⬝ᵣ Dial.turn R s) := by
  choose p h using Arrow.pick C T nt
  have inv (s : Bool) (x : Arrow G) : p (!s) (p s x)=x :=
    (h _ _).unique ((h _ _).inverse C) C
  let R : Op (Arrow G) := MulOpposite.op
    (show Equiv.Perm (Arrow G) from ⟨p false,p true,inv false,inv true⟩)
  let U : Op (Arrow G) := MulOpposite.op
    (show Equiv.Perm (Arrow G) from ⟨Arrow.reverse,Arrow.reverse,fun _ => rfl,fun _ => rfl⟩)
  have fixed (s : Bool) (x : Arrow G) : (p s x).x=x.x := (h s x).1.symm
  have adj (s : Bool) (x : Arrow G) : G.Adj x.x (p s x).y := fixed s x ▸ (p s x).edge
  have distinct (x : Arrow G) : (p false x).y≠(p true x).y := (h _ _).diff (h _ _) C
  have cube (x : Arrow G) : p false (p false x)=p true x := by
    have a := adj false (p false x)
    rw [fixed] at a
    apply Arrow.equal (by simp only [fixed])
    have d : (p false (p false x)).y≠x.y := by
      have d1 := distinct (p false x)
      have vv : p true (p false x)=x := inv false x
      rw [vv] at d1
      exact d1
    rcases three hd x.edge (adj false x) (adj true x) a (h false x).ne (h true x).ne (distinct x) with e|e|e
    · exact (d e).elim
    · exact ((h false (p false x)).ne e.symm).elim
    · exact e
  refine ⟨R,U,?_,fun _ => rfl,?_⟩
  · constructor
    · constructor
      · apply act_ext
        intro x
        change p false (p false (p false x))=x
        rw [cube]
        exact inv false x
      · exact act_ext (fun _ => rfl)
      · rfl
      · intro _ _
        exact one_mul _
      · intro _;rw [one_mul,mul_one]
      · intro a s
        rw [one_mul,mul_one]
        simp [bit]
    · exact fixed false
    · exact fun _ _ => rfl
    · exact Arrow.edge
    · intro x s
      cases s
      · exact (h false x).ne
      · exact (h true x).ne
    · intro x y e
      have by' : G.Adj x.x y.y := e.symm ▸ y.edge
      refine ⟨zero,rfl,?_⟩
      rcases three hd x.edge (adj false x) (adj true x) by'
          (h false x).ne (h true x).ne (distinct x) with l|l|l
      · exact .inl (Arrow.equal e.symm l)
      · exact .inr ⟨false,Arrow.equal (e.symm.trans (fixed false x).symm) l⟩
      · exact .inr ⟨true,Arrow.equal (e.symm.trans (fixed true x).symm) l⟩
    · intro x y
      obtain ⟨g,e,l⟩ := T _ _ _ _ x.edge y.edge
      exact ⟨Arrow.image g,Arrow.equal e l,fun u => ((h false u).image C g).unique
        (h false (Arrow.image g u)) C,fun _ => rfl,fun _ _ => rfl⟩
  · intro s x
    cases s
    · exact h false x
    · exact h true x
end TwentyTwo.Single
#print axioms TwentyTwo.Single.Coloring.frame
