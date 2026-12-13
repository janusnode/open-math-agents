import TriTag22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Triple
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {f : Ring V → Bool} {k : Bool}
  {w v : W}

/-- Shortest-cycle tag words in a single graph have neither an
isolated three-letter agreement nor a nine-letter branch. -/
structure Compatible (w v : W) : Prop where
  mid : ∀ i j : I, w (i+1)=v (j+1) → w (i+2)=v (j+2) → w (i+3)=v (j+3) →
    w i=v j ∨ w (i+4)=v (j+4)
  long : ∀ i j : I, (∀ r : ℕ, r < 9 → w (i+↑r)=v (j+↑r)) → w (i+9)=v (j+9)

lemma Coloring.middle (h : Coloring G f k) (T : Tri G) (hg : Girth G)
    (no : ¬ cycleGraph 32 ⊑ G) (ga : Good G a) (gb : Good G b)
    (p : bits f a 0=bits f b 0) (q : bits f a 1=bits f b 1) (r : bits f a 2=bits f b 2) :
    bits f a 21=bits f b 21 ∨ bits f a 3=bits f b 3 := by
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ ga gb
  have e4 := (h.extendsAt ga gb g 0 e0 e1 e2 e3).mp p
  have e5 := (h.extendsAt ga gb g 1 e1 e2 e3 e4).mp q
  have e6 := (h.extendsAt ga gb g 2 e2 e3 e4 e5).mp r
  rcases (ga.map g).hover gb hg no e0 e1 e2 e3 e4 e5 e6 with e|e
  · exact .inr ((h.extendsAt ga gb g 3 e3 e4 e5 e6).mpr e)
  · left
    rw [← h.mapped a g]
    exact (h.prior (ga.map g) gb e0 e1 e2 e3).mpr e

lemma Tag.long (h : Tag G f) (T : Tri G) (hg : Girth G)
    (ga : Good G a) (gb : Good G b) (e : ∀ r : ℕ, r < 9 → bits f a ↑r=bits f b ↑r) :
    bits f a 9=bits f b 9 := by
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ ga gb
  have e4 := (h.extendsAt ga gb g 0 e0 e1 e2 e3).mp (e 0 (by decide))
  have e5 := (h.extendsAt ga gb g 1 e1 e2 e3 e4).mp (e 1 (by decide))
  have e6 := (h.extendsAt ga gb g 2 e2 e3 e4 e5).mp (e 2 (by decide))
  have e7 := (h.extendsAt ga gb g 3 e3 e4 e5 e6).mp (e 3 (by decide))
  have e8 := (h.extendsAt ga gb g 4 e4 e5 e6 e7).mp (e 4 (by decide))
  have e9 := (h.extendsAt ga gb g 5 e5 e6 e7 e8).mp (e 5 (by decide))
  have e10 := (h.extendsAt ga gb g 6 e6 e7 e8 e9).mp (e 6 (by decide))
  have e11 := (h.extendsAt ga gb g 7 e7 e8 e9 e10).mp (e 7 (by decide))
  have e12 := (h.extendsAt ga gb g 8 e8 e9 e10 e11).mp (e 8 (by decide))
  apply (h.extendsAt ga gb g 9 e9 e10 e11 e12).mpr
  by_contra hn
  exact ((ga.map g).atIndex 12).apart (gb.atIndex 12) hg e12 hn
    10 10 (by decide) (by decide) (by decide) e0

theorem Coloring.pair (h : Coloring G f k) (T : Tri G) (hg : Girth G)
    (no : ¬ cycleGraph 32 ⊑ G) (ga : Good G a) (gb : Good G b) :
    Compatible (bits f a) (bits f b) := by
  constructor
  · intro i j p q r
    have H := h.middle T hg no (ga.atIndex (i+1)) (gb.atIndex (j+1))
    simp only [bits_rot,rot,add_zero,add_assoc,show (1:I)+21=0 by decide,show (1:I)+1=2 by decide,
      show (1:I)+2=3 by decide,show (1:I)+3=4 by decide] at H
    exact H p q r
  · intro i j
    simpa only [bits_rot,rot] using h.long T hg (ga.atIndex i) (gb.atIndex j)

structure Scene (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (f : Ring V → Bool)
    (k : Bool) : Prop where
  color : Coloring G f k
  tri : Tri G
  tiny : Thin G
  degree : ∀ x, G.degree x=3
  no32 : ¬ cycleGraph 32 ⊑ G
  no64 : ¬ cycleGraph 64 ⊑ G

def Occurs (k : Bool) (w : W) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (_ : Fintype V) (_ : DecidableRel G.Adj)
    (f : Ring V → Bool) (a : Ring V), Scene G f k ∧ Good G a ∧ bits f a = w

lemma Occurs.rotated (h : Occurs k w) (i : I) : Occurs k (rot w i) := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := h
  exact ⟨V,G,n,a',f,atIndex a i,S,g.atIndex i,bits_rot _ _ _⟩

lemma Occurs.reversed (h : Occurs k w) : Occurs k (rev k w) := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := h
  exact ⟨V,G,n,a',f,flip a,S,g.flip,S.color.flipped g⟩

lemma Occurs.opposite (h : Occurs k w) : Occurs k (neg w) := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := h
  exact ⟨V,G,n,a',fun b => !(f b),a,{ S with color := S.color.neg },g,rfl⟩

lemma Occurs.self (h : Occurs k w) : Compatible w w := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := h
  exact S.color.pair S.tri S.tiny.hg S.no32 g g

lemma Occurs.across (h : Occurs k w) : Compatible w (rev k w) := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := h
  rw [← S.color.flipped g]
  exact S.color.pair S.tri S.tiny.hg S.no32 g g.flip
end TwentyTwo.Triple
