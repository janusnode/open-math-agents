import FrameMeet
import Star22
/-! Three disjoint exterior paths. It is enough to exclude contacts in
one direction for each pair. The algorithm uses the shorter central gap. -/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Framed.Chart
open TwentyTwo.Labels (Letter Word seq seq_succ)
open TwentyTwo.Star (Petal Contact Possible)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {A B C : Ring V} {w v m : Tagged} {a b : F}
  {i j : Fin 22} {d x y p q k : ℕ}

def clearPair (t : Bool) (w v : Tagged) (x y d : ℕ) :=
  let r := 22-x-y-d
  if d ≤ r then noHit t w v x y d else noHit t v w y x r

variable [Fintype V] [DecidableRel G.Adj]
lemma Play.separate (H : Play G f R π w a B)
    (K : Play G f R π v b C) (U : Uniform G t f R π) (F2 : Fiber R π)
    (l : Petal G A i x B) (r : Petal G A j y C)
    (hg : Girth G) (hd : ∀ v, G.degree v=3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+d)) (sep : 0<d ∧ x+y+d<22)
    (ok : clearPair t w v x y d = true) : ∀ u z, B u ≠ C z := by
  unfold clearPair at ok
  dsimp only at ok
  split at ok
  · exact H.apart K U F2 l r hg hd odd no32 gap sep ok
  have rev : i=j+↑(y+(22-x-y-d)) := by
    rw [gap,add_assoc,← Nat.cast_add, show x+d+(y+(22-x-y-d))=22 by omega]
    simp
  exact fun u z h => K.apart H U F2 r l hg hd odd no32 rev (by omega) ok z u h.symm

def star (t : Bool) (w : Tagged) (i : Fin 22) (s1 s2 s3 x y z g h k : ℕ) : Bool :=
  let B := Trim.variant t w s1
  let C := Trim.variant t w s2
  let D := Trim.variant t w s3
  let j := i+↑(x+g)
  let r := j+↑(y+h)
  decide (0<g ∧ 0<h ∧ 0<k ∧ g+h+k=10 ∧ x+y+z=12) &&
    Play.attaches (rotate w i.val) B x &&
    Play.attaches (rotate w j.val) C y &&
    Play.attaches (rotate w r.val) D z &&
    clearPair t B C x y g && clearPair t C D y z h && clearPair t D B z x k

lemma Play.star (H : Play G f R π w a A) (U : Uniform G t f R π) (F2 : Fiber R π)
    (hg : Girth G) (hd : ∀ v, G.degree v=3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (few : w.1.count 0 < 11) {s1 s2 s3 z g h : ℕ}
    (ok : Chart.star t w i s1 s2 s3 x y z g h k = true) : cycleGraph 64 ⊑ G := by
  simp only [Chart.star,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pg,ph,pk,gaps,width⟩,ea⟩,eb⟩,ec⟩,ab⟩,bc⟩,ca⟩ := ok
  have L : Trim.Live G f R π w := ⟨H.chart,few⟩
  obtain ⟨_,B,M,P⟩ := H.petal U _ (L.variant_ok U s1).toFace ea
  obtain ⟨_,C,N,Q⟩ := H.petal U _ (L.variant_ok U s2).toFace eb
  obtain ⟨_,D,O,T⟩ := H.petal U _ (L.variant_ok U s3).toFace ec
  have close : i = i+↑(x+g)+↑(y+h)+↑(z+k) := by
    rw [add_assoc,add_assoc,← Nat.cast_add,← Nat.cast_add,
      show x+g+(y+h+(z+k))=22 by omega]
    simp
  have sep1 := M.separate N U F2 P Q hg hd odd no32 (d:=g) rfl (by omega) ab
  have sep2 := N.separate O U F2 Q T hg hd odd no32 (d:=h) rfl (by omega) bc
  have sep3 := O.separate M U F2 T P hg hd odd no32 close (by omega) ca
  exact Star.star64 hg P Q T (d:=g) (e:=h) rfl rfl width gaps sep1
    (fun r s e => sep3 s r e.symm) sep2

def verify (t : Bool) (w : Tagged) (code : ℕ) : Bool :=
  let i := code % 32
  let a := (code >>> 5) % 128
  let b := (code >>> 12) % 128
  let c := (code >>> 19) % 128
  let x := (code >>> 26) % 16
  let y := (code >>> 30) % 16
  let g := (code >>> 34) % 16
  let h := (code >>> 38) % 16
  (decide (w.1.length=22 ∧ w.1.count 0 < 11) && cyclic w) &&
    star t w i a b c x y (12-x-y) g h (10-g-h)

def batch (t : Bool) : List Tagged → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | e::es,z::zs => verify t e z && batch t es zs

theorem covered {ws : List Tagged} {zs : List ℕ} (ok : batch t ws zs = true) :
    Covered t ws := by
  intro V F G _ _ f R π a U F2 hd hg odd no _ w mem hw
  have get {vs : List Tagged} {cs : List ℕ} (h : batch t vs cs = true) (p : w ∈ vs) :
      ∃ z, verify t w z = true := by
    induction vs generalizing cs with
    | nil => simp at p
    | cons x xs ih =>
      cases cs with
      | nil => simp [batch] at h
      | cons z zs =>
        rw [batch,Bool.and_eq_true] at h
        rcases List.mem_cons.mp p with rfl|r
        · exact ⟨z,h.1⟩
        exact ih h.2 r
  obtain ⟨z,v⟩ := get ok mem
  unfold verify at v
  dsimp only at v
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨len,few⟩,cy⟩,star⟩ := v
  obtain ⟨A,H⟩ := play (U.makeFace hg len hw cy) U a
  exact no 6 (by decide) (H.star U F2 hg hd odd (no 5 (by decide)) few star)
end TwentyTwo.Framed.Chart
#print axioms TwentyTwo.Framed.Chart.covered
