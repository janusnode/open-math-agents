import Dial
import TwentyTwoBase
/-!
# The projection of a frame walk

The two signs describe the two possible turns at each step. The initial
frame records an incoming edge, so every nonempty closed word gives a
cyclically nonbacktracking walk.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Dial
variable {V F : Type} {G : SimpleGraph V}
abbrev Op (F : Type) := (Equiv.Perm F)ᵐᵒᵖ

def act (x : F) (u : Op F) := MulOpposite.unop u x
infixl:73 " ⬝ᵣ " => act

@[simp] lemma act_one (x : F) : x ⬝ᵣ (1 : Op F)=x := rfl
lemma act_mul (x : F) (u v : Op F) : x ⬝ᵣ (u*v)=x ⬝ᵣ u ⬝ᵣ v := rfl
lemma act_ext {u v : Op F} (h : ∀ x, x ⬝ᵣ u=x ⬝ᵣ v) : u=v :=
  MulOpposite.unop_injective (Equiv.ext h)

def ok : Mode → Phase → Prop
  | .dart,h => h=zero
  | .pair,h | .twisted,h => h.2=false
  | .triple,_ => True

instance (d : Mode) (h : Phase) : Decidable (ok d h) := by
  cases d <;> unfold ok <;> infer_instance

structure Frame (G : SimpleGraph V) (d : Mode) (π : F → V)
    (R T : Op F) (H : Phase → Op F) : Prop extends Laws d R T H where
  fixed : ∀ x, π (x ⬝ᵣ R)=π x
  const : ∀ x h, π (x ⬝ᵣ H h)=π x
  adj : ∀ x, G.Adj (π x) (π (x ⬝ᵣ T))
  diff : ∀ x s, π (x ⬝ᵣ T) ≠ π (x ⬝ᵣ turn R s ⬝ᵣ T)
  phase : ∀ x y, π x=π y → ∃ h, ok d h ∧
    (y=x ⬝ᵣ H h ∨ ∃ s, y=x ⬝ᵣ turn R s ⬝ᵣ H h)
  trans : ∀ x y, ∃ g : F → F, g x=y ∧ (∀ u, g (u ⬝ᵣ R)=g u ⬝ᵣ R) ∧
      (∀ u, g (u ⬝ᵣ T)=g u ⬝ᵣ T) ∧ ∀ u h, g (u ⬝ᵣ H h)=g u ⬝ᵣ H h

variable {d : Mode} {π : F → V} {R T : Op F} {H : Phase → Op F} {w : Word}

def trace (π : F → V) (R T : Op F) (x : F) (u : Text) (i : ℕ) :=
  π (x ⬝ᵣ draw R T (u.take i))

lemma trace_zero (π : F → V) (R T : Op F) (x : F) (u : Text) :
    trace π R T x u 0=π x := by simp [trace,draw]

lemma mask_take (d : Mode) (h : Phase) (u : Text) (i : ℕ) :
    (mask d h u).w.take i=(mask d h (u.take i)).w := by
  induction u generalizing h i with
  | nil => simp [mask]
  | cons a u ih =>
    cases i <;> simp [mask,ih]

lemma mask_len (d : Mode) (h : Phase) (u : Text) :
    (mask d h u).w.length=u.length := by
  induction u generalizing h with
  | nil => rfl
  | cons a u ih => simp [mask,ih]

lemma rot_len (d : Mode) (u : Word) (i : ℕ) :
    (rot d u i).w.length=u.w.length := by
  simp only [rot,List.length_append,mask_len,List.length_take,List.length_drop]
  omega

namespace Frame
variable (S : Frame G d π R T H)
include S

lemma fixed_turn (x : F) (a : Bool) : π (x ⬝ᵣ turn R a)=π x := by
  cases a
  · exact S.fixed _
  · have h := S.fixed (x ⬝ᵣ R⁻¹)
    rw [← act_mul,inv_mul_cancel,act_one] at h
    exact h.symm

lemma end_eq (x : F) (hw : Closed R T H w) :
    trace π R T x w.w w.w.length=π x := by
  unfold trace
  rw [List.take_length,← S.const (x ⬝ᵣ draw R T w.w) w.h,← act_mul,hw,act_one]

lemma step (x : F) (u : Text) (i : ℕ) (hi : i < u.length) :
    G.Adj (trace π R T x u i) (trace π R T x u (i+1)) := by
  unfold trace
  rw [List.take_succ_eq_append_getElem hi,draw_append,draw,draw,mul_one,
    act_mul,act_mul,← S.fixed_turn (x ⬝ᵣ draw R T (u.take i)) u[i]]
  exact S.adj _

lemma back_step (x : F) : π (x ⬝ᵣ T ⬝ᵣ T)=π x := by
  rw [← act_mul,S.cross,S.const]

lemma path (x : F) (u : Text) : Path G (trace π R T x u) u.length := by
  refine ⟨S.step x u,?_⟩
  intro i h
  have hi : i < u.length := by omega
  let y := x ⬝ᵣ draw R T (u.take i) ⬝ᵣ turn R u[i]
  have hne := S.diff (y ⬝ᵣ T) u[i+1]
  rw [S.back_step] at hne
  unfold trace
  rw [List.take_succ_eq_append_getElem h,List.take_succ_eq_append_getElem hi,
    draw_append,draw,draw,mul_one,draw_append,draw,draw,mul_one]
  simpa only [y,act_mul,S.fixed_turn] using hne

lemma along (hw : Closed R T H w) (x : F) {n : ℕ} [NeZero n] (s : w.w.length=n)
    (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    trace π R T (x ⬝ᵣ draw R T (w.w.take i.val)) (rot d w i.val).w k =
      trace π R T x w.w (i+↑k : Fin n).val := by
  have ht : (w.w.drop i.val).length=n-i.val := by rw [List.length_drop,s]
  have offset : (i+↑k : Fin n).val=(i.val+k)%n := by
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  unfold trace
  rw [offset]
  by_cases short : i.val+k<n
  · rw [Nat.mod_eq_of_lt short]
    dsimp only [rot]
    rw [List.take_append_of_le_length (by omega : k ≤ (w.w.drop i.val).length),
      ← act_mul,← draw_append]
    have a := List.take_append_drop i.val (w.w.take (i.val+k))
    rw [List.take_take,min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left] at a
    rw [a]
  · have h : draw R T w.w=H w.h := by
      exact eq_inv_of_mul_eq_one_left hw |>.trans (S.hinv _)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show i.val+k-n<n by omega)]
    dsimp only [rot]
    rw [List.take_append,List.take_of_length_le (show (w.w.drop i.val).length ≤ k by omega),
      ht,show k-(n-i.val)=i.val+k-n by omega,draw_append,act_mul,
      ← act_mul x,← draw_append,List.take_append_drop,h,mask_take,List.take_take,
      min_eq_left (by omega)]
    have t := S.masked w.h (w.w.take (i.val+k-n))
    rw [← S.const (x ⬝ᵣ H w.h ⬝ᵣ draw R T (mask d w.h (w.w.take (i.val+k-n))).w)
      (mask d w.h (w.w.take (i.val+k-n))).h,← act_mul,← t,← act_mul,
      ← mul_assoc,S.self,one_mul]

end Frame
end TwentyTwo.Dial
