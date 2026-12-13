import G22PathCheck
import SixFast

/-! A bounded certificate for several exterior faces. Each pair must
be disjoint, either by a label mismatch or via a short product of
the relator forced by the proposed contact. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} {A : Ring V} {d : Bool}
  {f : Letter → V → V} {l : Line}

structure Board6 where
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
  a4 : ℕ
  x4 : ℕ
  d4 : ℕ
  a5 : ℕ
  x5 : ℕ
  d5 : ℕ
  a6 : ℕ
  x6 : ℕ
  d6 : ℕ
  r12 : Plan
  r13 : Plan
  r14 : Plan
  r15 : Plan
  r16 : Plan
  r23 : Plan
  r24 : Plan
  r25 : Plan
  r26 : Plan
  r34 : Plan
  r35 : Plan
  r36 : Plan
  r45 : Plan
  r46 : Plan
  r56 : Plan

def check6 (d : Bool) (l : Line) (b : Board6) : Bool :=
  let ⟨i1,a1,x1,d1,a2,x2,d2,a3,x3,d3,a4,x4,d4,a5,x5,d5,a6,x6,d6,r12,r13,r14,r15,r16,r23,r24,r25,r26,r34,r35,r36,r45,r46,r56⟩ := b
  let m1 := orient d l a1
  let i2 := i1+↑(x1+d1)
  let m2 := orient d l a2
  let i3 := i2+↑(x2+d2)
  let m3 := orient d l a3
  let i4 := i3+↑(x3+d3)
  let m4 := orient d l a4
  let i5 := i4+↑(x4+d4)
  let m5 := orient d l a5
  let i6 := i5+↑(x5+d5)
  let m6 := orient d l a6
  decide (0<d1 ∧ 0<d2 ∧ 0<d3 ∧ 0<d4 ∧ 0<d5 ∧ 0<d6 ∧ x1+x2+x3+x4+x5+x6=13 ∧ d1+d2+d3+d4+d5+d6=9) &&
    attached l m1 i1 x1 &&
    attached l m2 i2 x2 &&
    attached l m3 i3 x3 &&
    attached l m4 i4 x4 &&
    attached l m5 i5 x5 &&
    attached l m6 i6 x6 &&
    safe d l m1 m2 i1 i2 x1 x2 (d1) r12 &&
    safe d l m1 m3 i1 i3 x1 x3 (d1+x2+d2) r13 &&
    safe d l m1 m4 i1 i4 x1 x4 (d1+x2+d2+x3+d3) r14 &&
    safe d l m1 m5 i1 i5 x1 x5 (d1+x2+d2+x3+d3+x4+d4) r15 &&
    safe d l m1 m6 i1 i6 x1 x6 (d1+x2+d2+x3+d3+x4+d4+x5+d5) r16 &&
    safe d l m2 m3 i2 i3 x2 x3 (d2) r23 &&
    safe d l m2 m4 i2 i4 x2 x4 (d2+x3+d3) r24 &&
    safe d l m2 m5 i2 i5 x2 x5 (d2+x3+d3+x4+d4) r25 &&
    safe d l m2 m6 i2 i6 x2 x6 (d2+x3+d3+x4+d4+x5+d5) r26 &&
    safe d l m3 m4 i3 i4 x3 x4 (d3) r34 &&
    safe d l m3 m5 i3 i5 x3 x5 (d3+x4+d4) r35 &&
    safe d l m3 m6 i3 i6 x3 x6 (d3+x4+d4+x5+d5) r36 &&
    safe d l m4 m5 i4 i5 x4 x5 (d4) r45 &&
    safe d l m4 m6 i4 i6 x4 x6 (d4+x5+d5) r46 &&
    safe d l m5 m6 i5 i6 x5 x6 (d5) r56

set_option maxHeartbeats 2200000 in
theorem Face.board6 [Fintype V] [DecidableRel G.Adj]
    (H : Face G d f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    {b : Board6} (ok : check6 d l b = true) : cycleGraph 128 ⊑ G := by
  obtain ⟨i1,a1,x1,d1,a2,x2,d2,a3,x3,d3,a4,x4,d4,a5,x5,d5,a6,x6,d6,r12,r13,r14,r15,r16,r23,r24,r25,r26,r34,r35,r36,r45,r46,r56⟩ := b
  simp only [check6,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd1,hd2,hd3,hd4,hd5,hd6,width,gaps⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e12⟩,e13⟩,e14⟩,e15⟩,e16⟩,e23⟩,e24⟩,e25⟩,e26⟩,e34⟩,e35⟩,e36⟩,e45⟩,e46⟩,e56⟩ := ok
  obtain ⟨_,h1⟩ := H.rebase a1
  obtain ⟨B1,M1,P1⟩ := H.petal h1 (attached_sound e1)
  obtain ⟨_,h2⟩ := H.rebase a2
  obtain ⟨B2,M2,P2⟩ := H.petal h2 (attached_sound e2)
  obtain ⟨_,h3⟩ := H.rebase a3
  obtain ⟨B3,M3,P3⟩ := H.petal h3 (attached_sound e3)
  obtain ⟨_,h4⟩ := H.rebase a4
  obtain ⟨B4,M4,P4⟩ := H.petal h4 (attached_sound e4)
  obtain ⟨_,h5⟩ := H.rebase a5
  obtain ⟨B5,M5,P5⟩ := H.petal h5 (attached_sound e5)
  obtain ⟨_,h6⟩ := H.rebase a6
  obtain ⟨B6,M6,P6⟩ := H.petal h6 (attached_sound e6)
  have v12 := M1.safe M2 H P1 P2 hg hd odd no32 (g:=d1)
    rfl (by omega) e12
  have v13 := M1.safe M3 H P1 P3 hg hd odd no32 (g:=d1+x2+d2)
    (by simp only [Nat.cast_add];abel) (by omega) e13
  have v14 := M1.safe M4 H P1 P4 hg hd odd no32 (g:=d1+x2+d2+x3+d3)
    (by simp only [Nat.cast_add];abel) (by omega) e14
  have v15 := M1.safe M5 H P1 P5 hg hd odd no32 (g:=d1+x2+d2+x3+d3+x4+d4)
    (by simp only [Nat.cast_add];abel) (by omega) e15
  have v16 := M1.safe M6 H P1 P6 hg hd odd no32 (g:=d1+x2+d2+x3+d3+x4+d4+x5+d5)
    (by simp only [Nat.cast_add];abel) (by omega) e16
  have v23 := M2.safe M3 H P2 P3 hg hd odd no32 (g:=d2)
    rfl (by omega) e23
  have v24 := M2.safe M4 H P2 P4 hg hd odd no32 (g:=d2+x3+d3)
    (by simp only [Nat.cast_add];abel) (by omega) e24
  have v25 := M2.safe M5 H P2 P5 hg hd odd no32 (g:=d2+x3+d3+x4+d4)
    (by simp only [Nat.cast_add];abel) (by omega) e25
  have v26 := M2.safe M6 H P2 P6 hg hd odd no32 (g:=d2+x3+d3+x4+d4+x5+d5)
    (by simp only [Nat.cast_add];abel) (by omega) e26
  have v34 := M3.safe M4 H P3 P4 hg hd odd no32 (g:=d3)
    rfl (by omega) e34
  have v35 := M3.safe M5 H P3 P5 hg hd odd no32 (g:=d3+x4+d4)
    (by simp only [Nat.cast_add];abel) (by omega) e35
  have v36 := M3.safe M6 H P3 P6 hg hd odd no32 (g:=d3+x4+d4+x5+d5)
    (by simp only [Nat.cast_add];abel) (by omega) e36
  have v45 := M4.safe M5 H P4 P5 hg hd odd no32 (g:=d4)
    rfl (by omega) e45
  have v46 := M4.safe M6 H P4 P6 hg hd odd no32 (g:=d4+x5+d5)
    (by simp only [Nat.cast_add];abel) (by omega) e46
  have v56 := M5.safe M6 H P5 P6 hg hd odd no32 (g:=d5)
    rfl (by omega) e56
  exact star128 hg P1 P2 P3 P4 P5 P6
    (d1:=d1) (d2:=d2) (d3:=d3) (d4:=d4) (d5:=d5) (d6:=d6) rfl rfl rfl rfl rfl width gaps
    v12 v13 v14 v15 v16 v23 v24 v25 v26 v34 v35 v36 v45 v46 v56

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.board6
