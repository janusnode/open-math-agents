import DuoFour22
import DuoUnique22
/-!
# From the binary classification to a two-edge result
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo
open Double
variable {V : Type} {G : SimpleGraph V} {f : Ring V → Bool} {k : Bool}

lemma Double.Tag.unique (h : Tag G f)
    (per : ∀ a, Good G a → ∀ i : I, bits f a (i+2)=bits f a i) : Unique4 G := by
  have aux (n : ℕ) (a b : Ring V) (ga : Good G a) (gb : Good G b)
      (e0 : a 0=b 0) (e1 : a 1=b 1) (e2 : a 2=b 2) (e3 : a 3=b 3)
      (e4 : a 4=b 4) : a ↑n=b ↑n := by
    induction n generalizing a b with
    | zero => exact e0
    | succ n ih =>
      rw [Nat.cast_succ]
      have ext := h.extendsAt ga gb (SimpleGraph.Iso.refl)
      have e : bits f a 2=bits f b 2 := (per a ga 0).trans
        (((ext 0 e0 e1 e2).mpr e3).trans (per b gb 0).symm)
      exact ih _ _ ga.shift gb.shift e1 e2 e3 e4 ((ext 2 e2 e3 e4).mp e)
  intro a b ga gb e0 e1 e2 e3 e4
  funext i
  simpa using aux i.val a b ga gb e0 e1 e2 e3 e4

variable [Fintype V] [DecidableRel G.Adj]

theorem Double.Scene.unique (S : Scene G f k) (C : Spectrum) : Unique4 G := by
  apply S.color.toTag.unique
  intro a ga
  exact C.period (k:=k) ⟨V,G,_,_,f,a,S,ga,rfl⟩

theorem Duo.fromSpectrum (T : Duo G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (hb : G.IsBipartite) (nt : ¬Tri G) (C : Spectrum) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  right
  by_cases h64 : cycleGraph 64 ⊑ G
  · exact .inl h64
  right
  by_contra h128
  obtain ⟨f,h⟩ := Double.tags T hd nt
  obtain ⟨k,c⟩ := h.color T
  have S : Scene G f k := ⟨c,T,⟨hg,Scope.odd_free hb 11 (by decide)⟩,hd,h32,h64,h128,hb⟩
  exact h128 ((T.uniqueFour hd hg hb nt (S.unique C)).resolve_left h32)

end TwentyTwo
#print axioms TwentyTwo.Duo.fromSpectrum
