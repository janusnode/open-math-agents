import G22PathCheck

/-! A bounded certificate for several exterior faces. Each pair must
be disjoint, either by a label mismatch or via a short product of
the relator forced by the proposed contact. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} {A : Ring V} {d : Bool}
  {f : Letter → V → V} {l : Line}

structure Board3 where
  i1 : Index
  a1 : ℕ
  x1 : ℕ
  d1 : ℕ
  a2 : ℕ
  x2 : ℕ
  d2 : ℕ
  a3 : ℕ
  x3 : ℕ
  d3 : ℕ
  r12 : Plan
  r13 : Plan
  r23 : Plan

def check3 (d : Bool) (l : Line) (b : Board3) : Bool :=
  let ⟨i1,a1,x1,d1,a2,x2,d2,a3,x3,d3,r12,r13,r23⟩ := b
  let m1 := orient d l a1
  let i2 := i1+↑(x1+d1)
  let m2 := orient d l a2
  let i3 := i2+↑(x2+d2)
  let m3 := orient d l a3
  decide (0<d1 ∧ 0<d2 ∧ 0<d3 ∧ x1+x2+x3=12 ∧ d1+d2+d3=10) &&
    attached l m1 i1 x1 &&
    attached l m2 i2 x2 &&
    attached l m3 i3 x3 &&
    safe d l m1 m2 i1 i2 x1 x2 (d1) r12 &&
    safe d l m1 m3 i1 i3 x1 x3 (d1+x2+d2) r13 &&
    safe d l m2 m3 i2 i3 x2 x3 (d2) r23

set_option maxHeartbeats 2200000 in
theorem Face.board3 [Fintype V] [DecidableRel G.Adj]
    (H : Face G d f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    {b : Board3} (ok : check3 d l b = true) : cycleGraph 64 ⊑ G := by
  obtain ⟨i1,a1,x1,d1,a2,x2,d2,a3,x3,d3,r12,r13,r23⟩ := b
  simp only [check3,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd1,hd2,hd3,width,gaps⟩,e1⟩,e2⟩,e3⟩,e12⟩,e13⟩,e23⟩ := ok
  obtain ⟨_,h1⟩ := H.rebase a1
  obtain ⟨B1,M1,P1⟩ := H.petal h1 (attached_sound e1)
  obtain ⟨_,h2⟩ := H.rebase a2
  obtain ⟨B2,M2,P2⟩ := H.petal h2 (attached_sound e2)
  obtain ⟨_,h3⟩ := H.rebase a3
  obtain ⟨B3,M3,P3⟩ := H.petal h3 (attached_sound e3)
  have v12 := M1.safe M2 H P1 P2 hg hd odd no32 (g:=d1)
    rfl (by omega) e12
  have v13 := M1.safe M3 H P1 P3 hg hd odd no32 (g:=d1+x2+d2)
    (by simp only [Nat.cast_add];abel) (by omega) e13
  have v23 := M2.safe M3 H P2 P3 hg hd odd no32 (g:=d2)
    rfl (by omega) e23
  exact star64 hg P1 P2 P3
    (d:=d1) (e:=d2) (f:=d3) rfl rfl width gaps
    v12 v13 v23

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.board3
