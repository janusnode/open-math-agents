import TwentyTwoBase
/-!
# A missing turn determines an invariant perfect matching

In a cubic vertex-transitive graph with a 22-cycle on every edge, an
uncovered two-edge path determines a distinguished edge at every vertex.
These edges form a perfect matching. Every 22-cycle alternates between
matching edges and the two remaining neighbors.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def atIndex (c : Ring V) (i : Fin 22) : Ring V := fun j => c (j+i)

lemma Good.atIndex (h : Good G c) (i : Fin 22) : Good G (TwentyTwo.atIndex c i) :=
  ⟨h.inj.comp (add_left_injective i), fun j => by
    simpa only [TwentyTwo.atIndex, add_right_comm j 1 i] using h.step (j+i)⟩

lemma Good.map (h : Good G c) (g : G ≃g G) : Good G (g ∘ c) :=
  ⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩

namespace Missing
variable [Fintype V]

lemma symmetricTurn (x u v : V) : (turn G x u v).card = (turn G x v u).card := by
  have aux (r s : V) : (turn G x r s).card ≤ (turn G x s r).card := by
    apply card_le_card_of_injOn flip
    · intro c hc
      obtain ⟨h,h0,h1,h9⟩ := mt.mp hc
      exact mt.mpr ⟨h.flip,h0,h9,h1⟩
    · intro a _ b _ he
      funext i
      simpa [flip] using congrFun he (-i)
  exact le_antisymm (aux u v) (aux v u)

lemma symmetricSide (x u : V) : (side G x u).card = (side G u x).card := by
  have aux (r s : V) : (side G r s).card ≤ (side G s r).card := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨h,h0,h1⟩ := ms.mp hc
      exact ms.mpr ⟨h.rev,h1,h0⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux x u) (aux u x)

lemma uniform (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (x y : V) :
    (base G x).card = (base G y).card := by
  have aux (x y : V) : (base G x).card ≤ (base G y).card := by
    obtain ⟨g,rfl⟩ := ht x y
    apply card_le_card_of_injOn (fun c => g ∘ c)
    · intro c hc
      obtain ⟨h,he⟩ := mb.mp hc
      exact mb.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
        congrArg g he⟩
    · intro a _ b _ he
      exact funext fun i => g.injective (congrFun he i)
  exact le_antisymm (aux x y) (aux y x)

structure Star (G : SimpleGraph V) (x y u v : V) : Prop where
  e : G.Adj x y
  f : G.Adj x u
  g : G.Adj x v
  ne1 : y ≠ u
  ne2 : y ≠ v
  ne3 : u ≠ v

omit [Fintype V] in
lemma Star.sw (h : Star G x y u v) : Star G x y v u :=
  ⟨h.e,h.g,h.f,h.ne2,h.ne1,h.ne3.symm⟩
omit [Fintype V] in
lemma Star.tr (h : Star G x y u v) : Star G x u y v :=
  ⟨h.f,h.e,h.g,h.ne1.symm,h.ne3,h.ne2⟩

section Counts
variable [DecidableRel G.Adj]

lemma Star.split (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (side G x y).card = (turn G x y u).card + (turn G x y v).card := by
  have he : side G x y = turn G x y u ∪ turn G x y v := by
    ext c
    rw [ms, mem_union, mt, mt]
    constructor
    · rintro ⟨hc,h0,h1⟩
      have adj : G.Adj x (c 21) := by rw [← h0]; exact (hc.step 21).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (21 : Fin 22) ≠ 1) (hy.trans h1.symm)).elim
      · exact Or.inl ⟨hc,h0,h1,hu⟩
      · exact Or.inr ⟨hc,h0,h1,hv⟩
    · tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    h.ne3 ((mt.mp ha).2.2.2.symm.trans (mt.mp hb).2.2.2)

lemma Star.total (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (base G x).card = 2 * ((side G x y).card + (turn G x u v).card) := by
  have he : base G x = side G x y ∪ (side G x u ∪ side G x v) := by
    ext c
    simp only [mb, mem_union, ms]
    constructor
    · rintro ⟨hc,h0⟩
      have adj : G.Adj x (c 1) := by rw [← h0]; exact hc.step 0
      have := three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3
      tauto
    · tauto
  have dd (r s : V) (hne : r ≠ s) : Disjoint (side G x r) (side G x s) :=
    disjoint_left.mpr fun _ ha hb => hne ((ms.mp ha).2.2.symm.trans (ms.mp hb).2.2)
  rw [he,card_union_of_disjoint (disjoint_union_right.mpr ⟨dd y u h.ne1,dd y v h.ne2⟩),
    card_union_of_disjoint (dd u v h.ne3),h.tr.split hd,h.sw.tr.split hd,h.split hd,
    symmetricTurn x u y, symmetricTurn x v y, symmetricTurn x v u]
  omega

end Counts

lemma side_le_of_map {x y : V} (g : G ≃g G) :
    (side G x y).card ≤ (side G (g x) (g y)).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨h,h0,h1⟩ := ms.mp hc
    exact ms.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
      congrArg g h0,congrArg g h1⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)



def Forced (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ (base G x).card = 2 * (side G x y).card

lemma side_map (g : G ≃g G) (x y : V) :
    (side G (g x) (g y)).card = (side G x y).card := by
  apply le_antisymm _ (side_le_of_map g)
  simpa using side_le_of_map (x := g x) (y := g y) g.symm

structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  girth : Girth G
  used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  missing : ∃ x y u v, Star G x y u v ∧ (turn G x u v).card = 0

variable [DecidableRel G.Adj]

lemma Forced.symm (h : Forced G x y) (S : Setup G) : Forced G y x := by
  refine ⟨h.1.symm, ?_⟩
  rw [uniform S.vt y x, symmetricSide y x]
  exact h.2

lemma Forced.map (h : Forced G x y) (S : Setup G) (g : G ≃g G) :
    Forced G (g x) (g y) := by
  refine ⟨g.map_rel_iff.mpr h.1, ?_⟩
  rw [side_map, uniform S.vt (g x) x]
  exact h.2

lemma Setup.exists_forced (S : Setup G) (x : V) : ∃ y, Forced G x y := by
  obtain ⟨t,z,p,q,h,he⟩ := S.missing
  have hF : Forced G t z := ⟨h.e, by rw [h.total S.cubic, he, add_zero]⟩
  obtain ⟨g,hg⟩ := S.vt t x
  exact ⟨g z,hg ▸ hF.map S g⟩

lemma Forced.miss (h : Forced G x y) (S : Setup G) (t : Star G x y u v) :
    (turn G x u v).card = 0 := by
  have hh := h.2
  rw [t.total S.cubic] at hh
  omega

lemma Forced.contains (h : Forced G x y) (S : Setup G) (hc : Good G c)
    (h0 : c 0 = x) : c 1 = y ∨ c 21 = y := by
  by_contra! hn
  have hs : Star G x y (c 1) (c 21) :=
    ⟨h.1, by rw [← h0]; exact hc.step 0, by rw [← h0]; exact (hc.step 21).symm,
      hn.1.symm,hn.2.symm,hc.inj.ne (by decide)⟩
  have he := h.miss S hs
  have hp := card_pos.mpr (show (turn G x (c 1) (c 21)).Nonempty from
    ⟨c,mt.mpr ⟨hc,h0,rfl,rfl⟩⟩)
  omega

lemma Forced.unique (h : Forced G x y) (S : Setup G) (h' : Forced G x u) : y = u := by
  by_contra hn
  obtain ⟨v,hv,hyv,huv⟩ := fourth S.cubic h.1 h'.1 hn
  obtain ⟨c,hc⟩ := S.used x v hv
  obtain ⟨hc',h0,h1⟩ := ms.mp hc
  have h9 := (h.contains S hc' h0).resolve_left (by rw [h1]; exact hyv.symm)
  have h9' := (h'.contains S hc' h0).resolve_left (by rw [h1]; exact huv.symm)
  exact hn (h9.symm.trans h9')

lemma Setup.either (S : Setup G) (hc : Good G c) :
    Forced G (c 0) (c 1) ∨ Forced G (c 0) (c 21) := by
  obtain ⟨w,hw⟩ := S.exists_forced (c 0)
  rcases hw.contains S hc rfl with h1|h9
  · exact Or.inl (h1.symm ▸ hw)
  · exact Or.inr (h9.symm ▸ hw)

lemma Setup.not_next (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ¬ Forced G (c 1) (c 2) := fun hh =>
  hc.inj.ne (by decide : (0 : Fin 22) ≠ 2) ((h.symm S).unique S hh)

lemma Setup.next (S : Setup G) (hc : Good G c) (h : ¬ Forced G (c 0) (c 1)) :
    Forced G (c 1) (c 2) := by
  rcases S.either hc.shift with hh|hh
  · exact hh
  · exact (h (hh.symm S)).elim

lemma Setup.two (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    Forced G (c 2) (c 3) := S.next hc.shift (S.not_next hc h)

lemma Setup.alternating (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ∀ i : Fin 22, Forced G (c i) (c (i+1)) ↔ i.val % 2 = 0 := by
  have h2 := S.two hc h
  have h4 : Forced G (c 4) (c 5) := S.two (hc.atIndex 2) h2
  have h6 : Forced G (c 6) (c 7) := S.two (hc.atIndex 4) h4
  have h8 : Forced G (c 8) (c 9) := S.two (hc.atIndex 6) h6
  have h10 : Forced G (c 10) (c 11) := S.two (hc.atIndex 8) h8
  have h12 : Forced G (c 12) (c 13) := S.two (hc.atIndex 10) h10
  have h14 : Forced G (c 14) (c 15) := S.two (hc.atIndex 12) h12
  have h16 : Forced G (c 16) (c 17) := S.two (hc.atIndex 14) h14
  have h18 : Forced G (c 18) (c 19) := S.two (hc.atIndex 16) h16
  have h20 : Forced G (c 20) (c 21) := S.two (hc.atIndex 18) h18
  intro i
  fin_cases i
  · exact iff_of_true h (by decide)
  · exact iff_of_false (S.not_next hc h) (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 2) h2) (by decide)
  · exact iff_of_true h4 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 4) h4) (by decide)
  · exact iff_of_true h6 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 6) h6) (by decide)
  · exact iff_of_true h8 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 8) h8) (by decide)
  · exact iff_of_true h10 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 10) h10) (by decide)
  · exact iff_of_true h12 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 12) h12) (by decide)
  · exact iff_of_true h14 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 14) h14) (by decide)
  · exact iff_of_true h16 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 16) h16) (by decide)
  · exact iff_of_true h18 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 18) h18) (by decide)
  · exact iff_of_true h20 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 20) h20) (by decide)

end Missing
end TwentyTwo
