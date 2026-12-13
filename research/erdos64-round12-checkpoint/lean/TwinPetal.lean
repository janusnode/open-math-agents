import TwinChoices
/-!
# Contacts of two neighbors of a central face
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r : Pin} {i j : Slot}

structure Petal (G : SimpleGraph V) (M : V → V) (a : Ring V) (i : Slot) (b : Ring V)
    : Prop extends Face G M b where
  edge : Bond a b (gate i)

lemma Petal.zero (h : Petal G M a i b) : b 0=a (pos i) := h.edge.zero.symm
lemma Petal.one (h : Petal G M a i b) : b 1=a (pos i+1) := by
  simpa [gate,show pos 0=0 from rfl,add_comm] using
    (h.edge.eq 1 (show (1:Pos).val < 2 by decide)).symm

lemma Petal.shift (h : Petal G M a i b) (k : Slot) : Petal G M (atIndex a (pos k)) (i-k) b := by
  refine ⟨h.toFace,?_⟩
  have z := h.edge.shift k 0
  have t : atIndex b (pos 0) = b := by funext x;simp [atIndex,show pos 0=0 from rfl]
  rw [t] at z
  simpa [gate] using z

lemma Petal.apart (h : Petal G M a i b) {k : Slot} (hn : k≠i) : a (pos k) ∉ Set.range b := by
  rintro ⟨l,e⟩
  have u : (pos k-pos i).val < 2 := h.edge.only _ _ e.symm
  exact hn ((by decide : ∀ i j : Slot, (pos j-pos i).val<2 → j=i) i k u)

lemma Petal.only (h : Petal G M a i b) (x : V) (u : x ∈ Set.range a) (v : x ∈ Set.range b) :
    x=b 0 ∨ x=b 1 := by
  obtain ⟨j,rfl⟩ := v
  obtain ⟨l,e⟩ := u
  have z : (j-0).val<2 := (h.edge.sym h.good.inj).only _ _ e.symm
  rcases (by decide : ∀ k : Pos, (k-0).val<2 → k=0 ∨ k=1) j z with e|e
  · exact Or.inl (congrArg b e)
  · exact Or.inr (congrArg b e)

lemma Bond.bounded (h : Bond a b p) (out : a 0 ∉ Set.range b) : inner p.r p.w := by
  have low : ¬(0-pos p.r).val < p.size := by
    intro l
    exact out ⟨_,by simpa using (h.eq _ l).symm⟩
  exact (by decide : ∀ a : Slot, ∀ b : Fin 5,
    ¬(0-pos a).val<2*(b.val+1) → inner a b) p.r p.w low

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Petal.candidates (f : Face G M a) (h : Petal G M a i b) (e : Petal G M a j c)
    (hn : i≠j) (z : Bond b c p) : p ∈ casesFor (j-i) := by
  have l := z.bounded (by rw [h.zero]; exact e.apart hn)
  have w := (z.sym e.good.inj).bounded (by rw [e.zero];exact h.apart hn.symm)
  have u : Petal G M (atIndex a (pos i)) 0 b := by simpa using h.shift i
  exact bounds _ (sub_ne_zero.mpr hn.symm) p.r p.s p.w l w
    (tri S (f.shift S i) h.toFace e.toFace u.edge z ((e.shift i).edge.sym e.good.inj))

lemma Petal.contact (f : Face G M a) (h : Petal G M a i b) (e : Petal G M a j c)
    (hn : i≠j) (m : Meets b c) : ∃ p ∈ casesFor (j-i), Bond b c p := by
  have root : Based G (a 0) a := Based.root _ rfl
  have out : ¬ Set.range b ⊆ Set.range c := by
    intro g
    exact e.apart hn (g ⟨0,h.zero⟩)
  obtain ⟨p,hp⟩ := existsBond S h.toFace e.toFace
    (root.neighbor f.good h.zero) (root.neighbor f.good e.zero) out m
  exact ⟨p,h.candidates S f e hn hp,hp⟩

end Twenty.Twin
