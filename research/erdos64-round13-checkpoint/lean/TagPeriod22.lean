import Color22
import Period22
/-!
# Period two of the five-edge path orbits

A forbidden four-letter pattern would give an exact six-edge overlap.
Eight consecutive matching letters force agreement on twelve edges.
The remaining ten edges lie on a unique shortest path by girth.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {f : Ring V → Bool}

def labels (f : Ring V → Bool) (a : Ring V) : Word.W := fun i => f (atIndex a i)

lemma labels_rot (f : Ring V → Bool) (a : Ring V) (i j : Fin 22) :
    labels f (atIndex a i) j=labels f a (i+j) := by
  unfold labels
  congr 1
  funext k
  simp only [atIndex,add_assoc,add_comm j i]

lemma FiveTag.extendsAt (h : FiveTag G f) (ga : Good G a) (gb : Good G b)
    (g : G ≃g G) (i : Fin 22)
    (e0 : g (a i)=b i) (e1 : g (a (1+i))=b (1+i)) (e2 : g (a (2+i))=b (2+i))
    (e3 : g (a (3+i))=b (3+i)) (e4 : g (a (4+i))=b (4+i)) :
    labels f a i=labels f b i ↔ g (a (5+i))=b (5+i) := by
  unfold labels
  rw [h.invariant (same_map g (atIndex a i))]
  exact h.agree ((ga.atIndex i).map g) (gb.atIndex i) (by simpa [atIndex] using e0) e1 e2 e3 e4

lemma FiveTag.middle (h : FiveTag G f) (T : Tetra G)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (ga : Good G a) (gb : Good G b)
    (p : labels f a 0=labels f b 0) (q : labels f a 1=labels f b 1) :
    labels f a 21=labels f b 21 ∨ labels f a 2=labels f b 2 := by
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := T _ _ ga gb
  have e5 := (h.extendsAt ga gb g 0 e0 e1 e2 e3 e4).mp p
  have e6 := (h.extendsAt ga gb g 1 e1 e2 e3 e4 e5).mp q
  rcases (ga.map g).hover gb hg h32 e0 e1 e2 e3 e4 e5 e6 with e|e
  · exact .inr ((h.extendsAt ga gb g 2 e2 e3 e4 e5 e6).mpr e)
  · exact .inl ((h.extendsAt ga gb g 21 e e0 e1 e2 e3).mpr e4)

lemma FiveTag.long (h : FiveTag G f) (T : Tetra G) (hg : Girth G)
    (ga : Good G a) (gb : Good G b) (e : ∀ k : ℕ, k < 8 → labels f a ↑k=labels f b ↑k) :
    labels f a 8=labels f b 8 := by
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := T _ _ ga gb
  have e5 := (h.extendsAt ga gb g 0 e0 e1 e2 e3 e4).mp (e 0 (by decide))
  have e6 := (h.extendsAt ga gb g 1 e1 e2 e3 e4 e5).mp (e 1 (by decide))
  have e7 := (h.extendsAt ga gb g 2 e2 e3 e4 e5 e6).mp (e 2 (by decide))
  have e8 := (h.extendsAt ga gb g 3 e3 e4 e5 e6 e7).mp (e 3 (by decide))
  have e9 := (h.extendsAt ga gb g 4 e4 e5 e6 e7 e8).mp (e 4 (by decide))
  have e10 := (h.extendsAt ga gb g 5 e5 e6 e7 e8 e9).mp (e 5 (by decide))
  have e11 := (h.extendsAt ga gb g 6 e6 e7 e8 e9 e10).mp (e 6 (by decide))
  have e12 := (h.extendsAt ga gb g 7 e7 e8 e9 e10 e11).mp (e 7 (by decide))
  apply (h.extendsAt ga gb g 8 e8 e9 e10 e11 e12).mpr
  by_contra hn
  exact ((ga.map g).atIndex 12).apart (gb.atIndex 12) hg e12 hn
    10 10 (by decide) (by decide) (by decide) e0

theorem FiveTag.period (h : FiveTag G f) (T : Tetra G)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (ga : Good G a) :
    f a=f (shift (shift a)) := by
  have r : Word.Regular (labels f a) := by
    constructor
    · intro i j p q
      have H := h.middle T hg h32 (ga.atIndex (i+1)) (ga.atIndex (j+1))
      simp only [labels_rot,add_zero,add_assoc,show (1:Fin 22)+21=0 by decide,
        show (1:Fin 22)+1=2 by decide,show (1:Fin 22)+2=3 by decide] at H
      exact H p q
    · intro i j
      simpa only [labels_rot] using h.long T hg (ga.atIndex i) (ga.atIndex j)
  have e : shift (shift a)=atIndex a 2 := by
    funext i
    simp only [shift,atIndex,add_assoc,show (1:Fin 22)+1=2 by decide]
  rw [e]
  have z : atIndex a 0=a := by funext i; simp [atIndex]
  simpa only [labels,z] using r.period

end TwentyTwo
#print axioms TwentyTwo.FiveTag.period
