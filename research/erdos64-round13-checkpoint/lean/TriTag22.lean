import TriColor22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Triple
abbrev I := Fin 22
abbrev W := I → Bool

def rot (w : W) (i : I) : W := fun j => w (i+j)
def neg (w : W) : W := fun i => !(w i)
def rev (k : Bool) (w : W) : W := fun i => w (-i-4) ^^ k
def wind (k : Bool) (w : W) : W := rev k (rot w 21)
def turn (k : Bool) (w : W) (z : ℕ) : W := rot (if z<22 then w else rev k w) z

variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {f : Ring V → Bool} {k : Bool}
def bits (f : Ring V → Bool) (a : Ring V) : W := fun i => f (atIndex a i)
def rho (a : Ring V) : Ring V := flip (atIndex a 4)

lemma Same.reverse (h : Same G a b) : Same G (rho a) (rho b) := by
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := h
  exact ⟨g,e4,e3,e2,e1,e0⟩

structure Coloring (G : SimpleGraph V) (f : Ring V → Bool) (k : Bool) : Prop
    extends Tag G f where
  flipbit : ∀ {c : Ring V}, Good G c → f (rho c) = (f c ^^ k)

theorem Tag.color (h : Tag G f) (T : Tri G) : ∃ k, Coloring G f k := by
  by_cases e : ∀ c, Good G c → f (rho c) = f c
  · exact ⟨false,h,fun {c} g => by simpa using e c g⟩
  push Not at e
  obtain ⟨a,ha,ne⟩ := e
  refine ⟨true,h,?_⟩
  intro b hb
  have aux (c : Ring V) (hc : Good G c) (he : f b = f c) : f (rho b) = f (rho c) :=
    h.invariant (h.same T hb hc he).reverse
  have first := aux a ha
  have second := aux (rho a) (ha.atIndex 4).flip
  have hh : rho (rho a) = a := by
    funext i
    change a (-(-i+4)+4) = a i
    apply congrArg a
    abel
  rw [hh] at second
  exact (by decide : ∀ u v x y : Bool, v ≠ u → (x = u → y = v) →
    (x = v → y = u) → y = (x ^^ true)) _ _ _ _ ne first second

lemma Coloring.neg (h : Coloring G f k) : Coloring G (fun v => !(f v)) k := by
  refine ⟨⟨fun e => congrArg Bool.not (h.invariant e),?_⟩,?_⟩
  · intro a b ga gb e0 e1 e2 e3
    simpa using h.agree ga gb e0 e1 e2 e3
  · intro a ga
    rw [h.flipbit ga]
    cases k <;> simp

lemma bits_zero (f : Ring V → Bool) (a : Ring V) : bits f a 0 = f a := by
  exact congrArg f (show atIndex a 0 = a by funext i;simp [atIndex])

lemma bits_rot (f : Ring V → Bool) (a : Ring V) (i : I) :
    bits f (atIndex a i) = rot (bits f a) i := by
  funext j
  unfold bits rot
  congr 1
  funext r
  simp only [atIndex, add_assoc,add_comm j i]

lemma Coloring.flipped (h : Coloring G f k) (ha : Good G a) :
    bits f (flip a) = rev k (bits f a) := by
  funext i
  unfold bits rev
  rw [← h.flipbit (ha.atIndex _)]
  congr 1
  funext j
  change a (-(j+i)) = a ((-j+4)+(-i-4))
  apply congrArg a
  abel

lemma Coloring.winged (h : Coloring G f k) (ha : Good G a) :
    bits f (wing a) = wind k (bits f a) := by
  rw [wing, h.flipped (ha.atIndex 21), bits_rot, wind]

lemma Tag.mapped (h : Tag G f) (a : Ring V) (g : G ≃g G) :
    bits f (g ∘ a) = bits f a := by
  funext i
  exact (h.invariant (same_map g (atIndex a i))).symm

lemma Tag.extendsAt (h : Tag G f) (ga : Good G a) (gb : Good G b)
    (g : G ≃g G) (i : I)
    (e0 : g (a i)=b i) (e1 : g (a (1+i))=b (1+i)) (e2 : g (a (2+i))=b (2+i))
    (e3 : g (a (3+i))=b (3+i)) :
    bits f a i=bits f b i ↔ g (a (4+i))=b (4+i) := by
  unfold bits
  rw [h.invariant (same_map g (atIndex a i))]
  exact h.agree ((ga.atIndex i).map g) (gb.atIndex i) (by simpa [atIndex] using e0) e1 e2 e3

lemma Coloring.prior (h : Coloring G f k) (ga : Good G a) (gb : Good G b)
    (e0 : a 0=b 0) (e1 : a 1=b 1) (e2 : a 2=b 2) (e3 : a 3=b 3) :
    bits f a 21=bits f b 21 ↔ a 21=b 21 := by
  have p : f (rho (atIndex a 21)) = f (rho (atIndex b 21)) ↔ a 21=b 21 :=
    h.agree ((ga.atIndex 21).atIndex 4).flip ((gb.atIndex 21).atIndex 4).flip e3 e2 e1 e0
  rw [h.flipbit (ga.atIndex 21),h.flipbit (gb.atIndex 21)] at p
  cases k <;> simpa [bits] using p
end TwentyTwo.Triple
