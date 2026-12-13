import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto
/-!
# Words in a local frame of a cubic graph

The frame points at one of the three adjacent edges. A turn chooses
one of the other two edges and a step crosses the pointed edge. Extra
binary coordinates may record the order of the other two edges and
the corresponding order across the pointed edge.

This file proves identities between such instructions in an abstract
group. The graph interpretation uses the opposite of a permutation group.
-/
namespace TwentyTwo.Dial

inductive Mode
  | dart
  | pair
  | twisted
  | triple
  deriving DecidableEq, Repr

abbrev Phase := Bool × Bool
abbrev Sign := Bool
abbrev Text := List Bool

def zero : Phase := (false,false)
def combine (a b : Phase) : Phase := (a.1 ^^ b.1,a.2 ^^ b.2)
infixl:65 " ⊕ₚ " => combine

def twist (d : Mode) : Phase := (decide (d=.twisted),false)
def swap (d : Mode) (h : Phase) := if d=.triple then h.swap else h
def bit (d : Mode) (h : Phase) : Bool := if d=.dart then false else h.1
def alt (d : Mode) (h : Phase) : Phase := swap d h ⊕ₚ twist d

lemma comb_self (h : Phase) : h ⊕ₚ h=zero := by decide +revert
lemma comb_comm (h k : Phase) : h ⊕ₚ k=k ⊕ₚ h := by decide +revert
lemma comb_zero (h : Phase) : h ⊕ₚ zero=h := by decide +revert
lemma twist_swap (d : Mode) : swap d (twist d)=twist d := by cases d <;> decide

structure Word where
  w : Text
  h : Phase
  deriving DecidableEq, Repr

def mask (d : Mode) : Phase → Text → Word
  | h, [] => ⟨[],h⟩
  | h, a::as =>
    let t := mask d (swap d h) as
    ⟨(a ^^ bit d h)::t.w,t.h⟩

/-- The input list is read in reverse order. -/
def turnback (d : Mode) : Phase → Text → Word
  | h, [] => ⟨[],alt d h⟩
  | h, a::as =>
    let q := alt d h
    let t := turnback d q as
    ⟨((!a) ^^ bit d q)::t.w,t.h⟩

def reflect (d : Mode) (u : Word) : Word :=
  let v := turnback d u.h u.w.reverse
  ⟨v.w,twist d ⊕ₚ v.h⟩

def mirror (d : Mode) (u : Word) (k : Phase) : Word :=
  let v := mask d k u.w
  ⟨v.w,v.h ⊕ₚ u.h ⊕ₚ k⟩

def rot (d : Mode) (u : Word) (n : ℕ) : Word :=
  let v := mask d u.h (u.w.take n)
  ⟨u.w.drop n ++ v.w,v.h⟩

def splice (d : Mode) (e g : Phase) (a b : Bool) (u v : Text) : Word :=
  let t := turnback d (e ⊕ₚ g) v.reverse
  ⟨(!b)::(u ++ (((!a) ^^ bit d e)::t.w)),t.h⟩

variable {A : Type*} [Group A]

def turn (R : A) (s : Bool) := if s then R⁻¹ else R

structure Laws (d : Mode) (R T : A) (H : Phase → A) : Prop where
  cube : R*R*R=1
  cross : T*T=H (twist d)
  unit : H zero=1
  mult : ∀ h k, H h*H k=H (h ⊕ₚ k)
  move : ∀ h, H h*T=T*H (swap d h)
  roll : ∀ h s, H h*turn R s=turn R (s ^^ bit d h)*H h

def draw (R T : A) : Text → A
  | [] => 1
  | a::x => turn R a*T*draw R T x

def Closed (R T : A) (H : Phase → A) (u : Word) : Prop := draw R T u.w * H u.h=1

variable {d : Mode} {R T : A} {H : Phase → A} {u v : Word}

lemma draw_append (R T : A) (x y : Text) :
    draw R T (x++y)=draw R T x*draw R T y := by
  induction x with
  | nil => simp [draw]
  | cons a x ih => simp [draw,ih,mul_assoc]

lemma turn_inv (R : A) (a : Bool) : (turn R a)⁻¹=turn R (!a) := by
  cases a <;> simp [turn]

namespace Laws
variable (S : Laws d R T H)
include S

lemma self (h : Phase) : H h*H h=1 := by rw [S.mult,comb_self,S.unit]

lemma hinv (h : Phase) : (H h)⁻¹=H h := inv_eq_of_mul_eq_one_right (S.self h)

lemma tinv : T⁻¹=T*H (twist d) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc,S.cross,S.self]

lemma turns (a : Bool) : turn R a*(turn R (!a))⁻¹=turn R (!a) := by
  have q : R*R=R⁻¹ := eq_inv_of_mul_eq_one_left S.cube
  cases a
  · simpa [turn] using q
  · simpa [turn] using congrArg Inv.inv q

lemma masked (h : Phase) (x : Text) :
    H h * draw R T x = draw R T (mask d h x).w * H (mask d h x).h := by
  induction x generalizing h with
  | nil => simp [mask,draw]
  | cons a x ih =>
    simp only [mask,draw]
    rw [← mul_assoc,← mul_assoc,S.roll,mul_assoc _ (H h) T,S.move]
    have k := ih (swap d h)
    simp only [mul_assoc] at k ⊢
    rw [k]

lemma turned (h : Phase) (x : Text) :
    H h * (draw R T x)⁻¹ * T⁻¹ =
      T * draw R T (turnback d h x.reverse).w * H (turnback d h x.reverse).h := by
  induction x using List.reverseRecOn generalizing h with
  | nil =>
    simp only [List.reverse_nil,turnback,draw,inv_one,mul_one,alt]
    rw [S.tinv,← mul_assoc,S.move,mul_assoc,S.mult]
  | append_singleton x a ih =>
    have he : H h*T⁻¹=T*H (alt d h) := by
      rw [S.tinv,← mul_assoc,S.move,mul_assoc,S.mult]
      rfl
    simp only [draw_append,draw,mul_one,mul_inv_rev,List.reverse_append,
      List.reverse_singleton,List.singleton_append,turnback]
    rw [← mul_assoc,← mul_assoc,he,mul_assoc _ (H _),turn_inv,S.roll]
    rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    have k := ih (alt d h)
    simp only [mul_assoc] at k ⊢
    rw [k]

lemma reflect_ok (hu : Closed R T H u) : Closed R T H (reflect d u) := by
  have e := S.turned u.h u.w
  have h : H u.h*(draw R T u.w)⁻¹=1 := by
    have r := congrArg Inv.inv hu
    simpa only [mul_inv_rev,inv_one,S.hinv] using r
  rw [h,one_mul,S.tinv,mul_assoc] at e
  have eq := mul_left_cancel e
  change draw R T (turnback d u.h u.w.reverse).w * H (twist d ⊕ₚ (turnback d u.h u.w.reverse).h)=1
  rw [comb_comm,← S.mult,← mul_assoc,← eq,S.self]

lemma mirror_ok (hu : Closed R T H u) (k : Phase) : Closed R T H (mirror d u k) := by
  have e : H k * (draw R T u.w * H u.h) * H k = 1 := by rw [hu,mul_one,S.self]
  rw [← mul_assoc,S.masked,mul_assoc,mul_assoc,← mul_assoc (H _),S.mult,S.mult] at e
  exact e

lemma rot_ok (hu : Closed R T H u) (n : ℕ) : Closed R T H (rot d u n) := by
  unfold Closed at hu
  rw [← List.take_append_drop n u.w,draw_append,mul_assoc] at hu
  have e := mul_eq_one_comm.mp hu
  rw [mul_assoc,S.masked,← mul_assoc,← draw_append] at e
  exact e

theorem splice_ok {a b : Bool} {p x y : Text} {e g : Phase}
    (hu : Closed R T H ⟨a::(p ++ b::x),e⟩)
    (hv : Closed R T H ⟨(!a)::(p ++ (!b)::y),g⟩) :
    Closed R T H (splice d e g a b x y) := by
  simp only [Closed,draw,draw_append] at hu hv
  have h1 : T * draw R T p * turn R b * T * draw R T x * H e * turn R a=1 := by
    have q := mul_eq_one_comm.mp (show turn R a *
      (T * draw R T p * turn R b * T * draw R T x * H e)=1 by
        simpa only [mul_assoc] using hu)
    exact q
  have h2 : T * draw R T p * turn R (!b) * T * draw R T y * H g * turn R (!a)=1 := by
    apply mul_eq_one_comm.mp
    simpa only [mul_assoc] using hv
  let L := T * draw R T p
  have he : turn R b * T * draw R T x * H e * turn R a =
      turn R (!b) * T * draw R T y * H g * turn R (!a) := by
    apply mul_left_cancel (a := L)
    simp only [L,← mul_assoc,h1,h2]
  have hm := congrArg (fun r => r * (turn R (!b) * T * draw R T y * H g * turn R (!a))⁻¹) he
  simp only [mul_inv_cancel] at hm
  simp only [mul_inv_rev] at hm
  rw [S.hinv] at hm
  simp only [← mul_assoc] at hm
  have step : turn R a*(turn R (!a))⁻¹=turn R (!a) := S.turns a
  rw [mul_assoc _ (turn R a),step,mul_assoc _ (H e) (turn R (!a)),S.roll] at hm
  simp only [← mul_assoc] at hm
  rw [mul_assoc _ (H e) (H g),S.mult] at hm
  have hq := mul_eq_one_comm.mp hm
  simp only [mul_assoc] at hq
  have k := S.turned (e ⊕ₚ g) y
  simp only [mul_assoc] at k
  rw [k] at hq
  have z : (turn R (!b))⁻¹ * turn R b = turn R (!b) := by
    simpa only [turn_inv,Bool.not_not] using S.turns b
  unfold Closed splice
  simp only [draw,draw_append]
  simp only [mul_assoc]
  rw [← mul_assoc,z] at hq
  exact hq

end Laws
end TwentyTwo.Dial
