import Star22
/-!
The boundary left by six disjoint detours around a shortest cycle.
Each detour replaces x edges with 22−x edges, so the final length is
22 + 6·22 − 2·13 = 128. The proof also permits a gap of zero.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
  {A B C D E F H : Ring V} {i1 i2 i3 i4 i5 i6 : Fin 22}
  {x1 x2 x3 x4 x5 x6 d1 d2 d3 d4 d5 d6 : ℕ}

private theorem addSix (width : x1+x2+x3+x4+x5+x6=13) (gaps : d1+d2+d3+d4+d5+d6=9) :
    (22-x1+d1)+(22-x2+d2)+(22-x3+d3)+(22-x4+d4)+(22-x5+d5)+(22-x6+d6) = 128 := by
  have a1 : 22-x1+x1=22 := Nat.sub_add_cancel (by omega)
  have a2 : 22-x2+x2=22 := Nat.sub_add_cancel (by omega)
  have a3 : 22-x3+x3=22 := Nat.sub_add_cancel (by omega)
  have a4 : 22-x4+x4=22 := Nat.sub_add_cancel (by omega)
  have a5 : 22-x5+x5=22 := Nat.sub_add_cancel (by omega)
  have a6 : 22-x6+x6=22 := Nat.sub_add_cancel (by omega)
  omega

set_option maxHeartbeats 1500000 in
theorem star128 (hg : Girth G)
    (hB : Petal G A i1 x1 B)
    (hC : Petal G A i2 x2 C)
    (hD : Petal G A i3 x3 D)
    (hE : Petal G A i4 x4 E)
    (hF : Petal G A i5 x5 F)
    (hH : Petal G A i6 x6 H)
    (e1 : i2 = i1+↑(x1+d1))
    (e2 : i3 = i2+↑(x2+d2))
    (e3 : i4 = i3+↑(x3+d3))
    (e4 : i5 = i4+↑(x4+d4))
    (e5 : i6 = i5+↑(x5+d5))
    (width : x1+x2+x3+x4+x5+x6=13) (gaps : d1+d2+d3+d4+d5+d6=9)
    (bc : ∀ r s, B r ≠ C s)
    (bd : ∀ r s, B r ≠ D s)
    (be : ∀ r s, B r ≠ E s)
    (bf : ∀ r s, B r ≠ F s)
    (bh : ∀ r s, B r ≠ H s)
    (cd : ∀ r s, C r ≠ D s)
    (ce : ∀ r s, C r ≠ E s)
    (cf : ∀ r s, C r ≠ F s)
    (ch : ∀ r s, C r ≠ H s)
    (de : ∀ r s, D r ≠ E s)
    (df : ∀ r s, D r ≠ F s)
    (dh : ∀ r s, D r ≠ H s)
    (ef : ∀ r s, E r ≠ F s)
    (eh : ∀ r s, E r ≠ H s)
    (fh : ∀ r s, F r ≠ H s)
    : cycleGraph 128 ⊑ G := by
  have eq13 : i3=i1+↑((x1+d1)+(x2+d2)) := by
    rw [e2,e1,add_assoc,← Nat.cast_add]
  have eq24 : i4=i2+↑((x2+d2)+(x3+d3)) := by
    rw [e3,e2,add_assoc,← Nat.cast_add]
  have eq35 : i5=i3+↑((x3+d3)+(x4+d4)) := by
    rw [e4,e3,add_assoc,← Nat.cast_add]
  have eq46 : i6=i4+↑((x4+d4)+(x5+d5)) := by
    rw [e5,e4,add_assoc,← Nat.cast_add]
  have eq14 : i4=i1+↑((x1+d1)+(x2+d2)+(x3+d3)) := by
    rw [e3,eq13,add_assoc,← Nat.cast_add]
  have eq25 : i5=i2+↑((x2+d2)+(x3+d3)+(x4+d4)) := by
    rw [e4,eq24,add_assoc,← Nat.cast_add]
  have eq36 : i6=i3+↑((x3+d3)+(x4+d4)+(x5+d5)) := by
    rw [e5,eq35,add_assoc,← Nat.cast_add]
  have eq15 : i5=i1+↑((x1+d1)+(x2+d2)+(x3+d3)+(x4+d4)) := by
    rw [e4,eq14,add_assoc,← Nat.cast_add]
  have eq26 : i6=i2+↑((x2+d2)+(x3+d3)+(x4+d4)+(x5+d5)) := by
    rw [e5,eq25,add_assoc,← Nat.cast_add]
  have eq16 : i6=i1+↑((x1+d1)+(x2+d2)+(x3+d3)+(x4+d4)+(x5+d5)) := by
    rw [e5,eq15,add_assoc,← Nat.cast_add]
  have e6 : i1=i6+↑(x6+d6) := by
    rw [eq16,add_assoc,← Nat.cast_add,show (x1+d1)+(x2+d2)+(x3+d3)+(x4+d4)+(x5+d5)+(x6+d6)=22 by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega]
    simp
  have p1 := hB.detour hg e1 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have p2 := hC.detour hg e2 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have p3 := hD.detour hg e3 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have p4 := hE.detour hg e4 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have p5 := hF.detour hg e5 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have p6 := hH.detour hg e6 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
  have t2 := p1.glue p2 (by
    rintro v a1 b
    · exact Zone.apart hB.a e1 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (bc u w h).elim) v a1 b)
  have t3 := t2.glue p3 (by
    rintro v (a1|a2) b
    · exact Zone.apart hB.a eq13 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (bd u w h).elim) v a1 b
    · exact Zone.apart hB.a e2 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (cd u w h).elim) v a2 b)
  have t4 := t3.glue p4 (by
    rintro v ((a1|a2)|a3) b
    · exact Zone.apart hB.a eq14 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (be u w h).elim) v a1 b
    · exact Zone.apart hB.a eq24 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (ce u w h).elim) v a2 b
    · exact Zone.apart hB.a e3 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (de u w h).elim) v a3 b)
  have t5 := t4.glue p5 (by
    rintro v (((a1|a2)|a3)|a4) b
    · exact Zone.apart hB.a eq15 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (bf u w h).elim) v a1 b
    · exact Zone.apart hB.a eq25 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (cf u w h).elim) v a2 b
    · exact Zone.apart hB.a eq35 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (df u w h).elim) v a3 b
    · exact Zone.apart hB.a e4 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (ef u w h).elim) v a4 b)
  have t6 := t5.glue p6 (by
    rintro v ((((a1|a2)|a3)|a4)|a5) b
    · exact Zone.apart hB.a eq16 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (bh u w h).elim) v a1 b
    · exact Zone.apart hB.a eq26 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (ch u w h).elim) v a2 b
    · exact Zone.apart hB.a eq36 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (dh u w h).elim) v a3 b
    · exact Zone.apart hB.a eq46 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (eh u w h).elim) v a4 b
    · exact Zone.apart hB.a e5 (by clear e1 e2 e3 e4 e5 eq13 eq24 eq35 eq46 eq14 eq25 eq36 eq15 eq26 eq16; omega)
        (fun u w h => (fh u w h).elim) v a5 b)
  rw [addSix width gaps] at t6
  exact t6.ring (by decide)

end TwentyTwo.Star
#print axioms TwentyTwo.Star.star128
