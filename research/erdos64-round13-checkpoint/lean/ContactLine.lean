import ContactPath
import Petal22
import TwentyTwoHover
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
variable {A B C P Q : Ring V} {i j : Fin 22} {x y d L N p q t : ℕ}

structure OuterArc (G : SimpleGraph V) (A P : Ring V) (L : ℕ) : Prop where
  good : Good G P
  big : 2 ≤ L
  small : L < 22
  src : P 0 ∈ Set.range A
  dst : P ↑L ∈ Set.range A
  inner : ∀ k : ℕ, 0 < k → k < L → P ↑k ∉ Set.range A

def mirror (P : Ring V) (n : ℕ) := TwentyTwo.flip (atIndex P ↑n)

lemma castDiff {m n : ℕ} (h : n ≤ m) :
    ((↑(m-n)) : Fin 22) = ↑m-↑n := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add, Nat.sub_add_cancel h]

lemma mir {m k : ℕ} (hk : k ≤ m) : mirror P m ↑k = P ↑(m-k) := by
  simp only [mirror, TwentyTwo.flip, atIndex, castDiff hk, sub_eq_neg_add]

lemma OuterArc.backwards (h : OuterArc G A P L) : OuterArc G A (mirror P L) L := by
  refine ⟨(h.good.atIndex _).flip,h.big,h.small,?_,?_,?_⟩
  · simpa [mirror,TwentyTwo.flip,atIndex] using h.dst
  · simpa [mirror,TwentyTwo.flip,atIndex] using h.src
  intro k hk hl
  rw [mir hl.le]
  exact h.inner _ (by omega) (by omega)

def outA (B : Ring V) (x : ℕ) := atIndex B ↑x
def outB (C : Ring V) := TwentyTwo.flip C

lemma c22 : ((22 : ℕ) : Fin 22) = 0 := by decide

lemma Petal.ends (h : Petal G A i x B) :
    outA B x 0 = A (i+↑x) ∧ outA B x ↑(22-x) = A i ∧
    outB B 0 = A i ∧ outB B ↑(22-x) = A (i+↑x) := by
  have e : B 0 = A i := by simpa using h.common 0 (Nat.zero_le _)
  have f := h.common x le_rfl
  have b := h.le
  simp [outA,outB,atIndex,TwentyTwo.flip,castDiff (show x ≤ 22 by omega),e,f]

lemma Petal.lineA (h : Petal G A i x B) (hg : Girth G) :
    OuterArc G A (outA B x) (22-x) := by
  have hb := h.le
  have hp := h.pos
  refine ⟨h.b.atIndex _,by omega,by omega,⟨_,h.ends.1.symm⟩,⟨_,h.ends.2.1.symm⟩,?_⟩
  rintro k hk hb' ⟨v,r⟩
  have z := (h.only hg r.symm).1
  change ((k : Fin 22)+↑x).val ≤ x at z
  rw [← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at z
  omega

lemma Petal.lineB (h : Petal G A i x B) (hg : Girth G) :
    OuterArc G A (outB B) (22-x) := by
  have hb := h.le
  have hp := h.pos
  refine ⟨h.b.flip,by omega,by omega,⟨_,h.ends.2.2.1.symm⟩,⟨_,h.ends.2.2.2.symm⟩,?_⟩
  rintro k hk hb' ⟨v,r⟩
  have z := (h.only hg r.symm).1
  change (-(k : Fin 22)).val ≤ x at z
  have w : (↑(22-k) : Fin 22) = -↑k := by rw [castDiff (by omega),c22,zero_sub]
  rw [← w, Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at z
  omega

lemma Petal.inside (h : Petal G A i x B) (k : Petal G A j y C)
    (hg : Girth G) (gap : j=i+↑(x+d)) (sep : 0<d ∧ x+y+d<22)
    (meet : ∃ v w, B v=C w) :
    ∃ a b : ℕ, 0<a ∧ a<22-x ∧ 0<b ∧ b<22-y ∧ outA B x ↑a = outB C ↑b := by
  obtain ⟨v,w,e⟩ := meet
  have bad (l : Fin 22) (f : B v = A l) : False := by
    obtain ⟨xv,g⟩ := h.only hg f
    obtain ⟨yw,r⟩ := k.only hg (e.symm.trans f)
    rw [g,gap,add_assoc] at r
    have rr := congrArg Fin.val (add_left_cancel r)
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show x+d < 22 by omega),
      Nat.mod_eq_of_lt (by omega)] at rr
    omega
  have hv : x < v.val := by
    by_contra! u
    apply bad (i+↑v.val)
    simpa using h.common v.val u
  have hw : y < w.val := by
    by_contra! u
    apply bad (j+↑w.val)
    simpa [e] using k.common w.val u
  refine ⟨v.val-x,22-w.val,by omega,by omega,by omega,by omega,?_⟩
  simpa [outA,outB,TwentyTwo.flip,atIndex,castDiff hv.le,
    castDiff (show w.val ≤ 22 by omega),c22] using e

end TwentyTwo.Star
