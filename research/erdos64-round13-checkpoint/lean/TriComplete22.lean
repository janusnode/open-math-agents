import TriLift22
import FourArc22
/-!
# The two-orbit case with unique four-edge completions

Only even rotations and reflections are needed to exclude contacts.
Choose a central cycle with an aligned corner. The even shifts of
that corner and adjacent ears in its orbit give all five junctions
of the 128-cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma Faces.aligned (e : Faces G a b) (h : Aligned G a) : Aligned G b := by
  obtain ⟨g,t⟩ := e
  have w : g ∘ a=b := funext t
  exact w ▸ h.map g

variable [Fintype V] [DecidableRel G.Adj]

lemma TwoOrbits.corner (h : TwoOrbits G) (H : Calm G) (ga : Good G a) :
    ∃ b c, Corner G a b c := by
  obtain ⟨b,l,_⟩ := (show AllEars G from h.ears).leg ga
  have ad : G.Adj (b 0) (a 21) := l.e.symm ▸ (ga.step 21).symm
  obtain ⟨d,gd,_,d1,d2,d3,d4⟩ := h.forward H.hd (l.good.atIndex 19) ad l.ne.symm
  change d 1=b 20 at d1
  change d 2=b 21 at d2
  change d 3=b 0 at d3
  have ad' : G.Adj (d 4) (a 20) := d4.symm ▸ (ga.step 20).symm
  have ne : a 20≠d 3 := by rw [d3,l.e]; exact ga.inj.ne (by decide)
  obtain ⟨f,gf,f0,f1,f2,f3,f4⟩ := h.forward H.hd gd.shift ad' ne
  have z : f 1=b 21 := f1.trans d2
  refine ⟨b,_,ga,l,⟨gf.atIndex 2,f2.trans (d3.trans l.e),f3.trans d4,f4,?_⟩,
    z.symm,(f0.trans d1).symm⟩
  change f 1≠a 1
  rw [z,← l.e1]
  exact l.good.inj.ne (by decide)

lemma TwoOrbits.corners (h : TwoOrbits G) (H : Calm G)
    (ga : Good G a) (al : Aligned G a) : Corners G a := by
  intro i hi
  have he : (i+2).val%2=0 := (by decide : ∀ j : Fin 22, j.val%2=0 → (j+2).val%2=0) i hi
  have w : Faces G a (atIndex a (i+2)) := H.spins a ga (i+2) he
  refine ⟨w.aligned al,fun b l ne => ?_⟩
  have e := h.leg H.hd (ga.atIndex (i+2)) l ne
  exact (w.trans (e.trans (h.reflect H.hd l.good))).aligned al

theorem Tri.uniqueFour (T : Tri G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (hb : G.IsBipartite) (nt : ¬Tetra G) (u : Unique4 G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  have h : TwoOrbits G := ⟨T,nt,u⟩
  have H : Calm G :=
    ⟨hd,hg,Scope.odd_free hb 11 (by decide),h32,(h.axes hd).spins,u⟩
  have ex : ∃ a, Good G a := by
    by_contra! hn
    exact nt (fun a _ ga => (hn a ga).elim)
  obtain ⟨a,ga⟩ := ex
  obtain ⟨b,c,j⟩ := h.corner H ga
  obtain ⟨d,gd,l⟩ := j.aligned
  obtain ⟨B,k⟩ := (show AllEars G from h.ears).corona gd
  exact .inr (k.cycle H (h.corners H gd l) hb)

end TwentyTwo
#print axioms TwentyTwo.Tri.uniqueFour
