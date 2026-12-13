import Mathlib.Data.Set.Finite.Lemmas
import LiftWindow
namespace TwentyTwo.Framed.Trim
open SimpleGraph
open TwentyTwo.Labels (Word Letter extend)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged} {u v : Word}

def Minimal (G : SimpleGraph V) (f : Letter → F → F) (R : F → F)
    (π : F → V) (w : Tagged) := ∀ z, Live G f R π z → w.1 ≤ z.1

lemma choose_minimum (A : Live G f R π w) :
    ∃ z, Live G f R π z ∧ Minimal G f R π z := by
  classical
  let B := List.Vector Letter 22 × Bool
  let word := fun a : B => (a.1.val,a.2)
  let S : Set Tagged := {z | Live G f R π z}
  have fs : S.Finite := by
    apply (Set.finite_range word).subset
    intro z hz
    have zf : Live G f R π z := hz
    exact ⟨(⟨z.1,zf.len⟩,z.2),rfl⟩
  exact Set.exists_min_image S Prod.fst fs ⟨w,A⟩

lemma smaller {s r : Word} (a : u <+: s) (b : v <+: r) (j : ℕ)
    (hu : j < u.length) (hv : j < v.length)
    (eq : u.take j = v.take j) (h : slot u j < slot v j) : s < r := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := b
  induction j generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons i u =>
      cases v with
      | nil => simp at hv
      | cons l v => exact List.Lex.rel (show i<l from h)
  | succ j ih =>
    cases u with
    | nil => simp at hu
    | cons i u =>
      cases v with
      | nil => simp at hv
      | cons l v =>
        rw [List.take_succ_cons,List.take_succ_cons,List.cons.injEq] at eq
        obtain ⟨rfl,h'⟩ := eq
        exact List.Lex.cons (ih (by simpa using hu) (by simpa using hv) h' h)

lemma Minimal.first (M : Minimal G f R π w) (A : Live G f R π w)
    {z : Tagged} (B : Live G f R π z) (h : z.1.take 1 = [0]) : w.1.take 1 = [0] := by
  have pos : 0 < w.1.length := by rw [A.len];decide
  have le : slot w.1 0 ≤ slot z.1 0 := by
    by_contra! bad
    exact (not_lt_of_ge (M _ B)) (smaller (List.prefix_refl _) (List.prefix_refl _)
      0 (by rw [B.len];decide) pos rfl bad)
  have z0 : slot z.1 0=0 := by
    have eq := congrArg (fun v => slot v 0) h
    change slot (z.1.take 1) 0 = 0 at eq
    simpa [slot,List.getElem?_take] using eq
  rw [z0,slot,List.getElem?_eq_getElem pos] at le
  have e : w.1[0]=0 := le_antisymm le (by exact Fin.zero_le _)
  rw [List.take_succ_eq_append_getElem pos,e];rfl

lemma Minimal.no_earlier (M : Minimal G f R π w) (A : Live G f R π w)
    (U : Uniform G t f R π) (h : u <+: w.1) (i : ℕ) (e : Bool) (j : ℕ) :
    earlier u i e j ≠ true := by
  intro eq
  rw [earlier,decide_eq_true_eq] at eq
  obtain ⟨lt,eq,l⟩ := eq
  have H : Window G f R π u := ⟨w,A,h⟩
  obtain ⟨z,B,k⟩ := (H.drop U i (by omega)).twisted U e
  exact (not_lt_of_ge (M _ B)) (smaller k h j
    (by rw [twist,List.length_map,List.length_drop];omega) (by omega) eq l)

lemma Minimal.no_prev (M : Minimal G f R π w) (A : Live G f R π w)
    (U : Uniform G t f R π) (h : u <+: w.1) (i : ℕ) (e : Bool) (j : ℕ) :
    prev t u i e j ≠ true := by
  intro eq
  rw [prev,Bool.and_eq_true,decide_eq_true_eq,lower,decide_eq_true_eq] at eq
  obtain ⟨m,lt,le,g,l⟩ := eq
  have H : Window G f R π u := ⟨w,A,h⟩
  obtain ⟨z,B,k⟩ := ((H.cut (i+1)).reverse U (by rw [List.length_take];omega)).twisted U e
  exact (not_lt_of_ge (M _ B)) (smaller k h j lt le g l)

lemma advance (A : Live G f R π w) (U : Uniform G t f R π) (x : F) (i : ℕ)
    (h : i+1 < w.1.length) :
    ∃ e, extend true (w.1.take (i+1)) e = w.1.take (i+2) := by
  have k := Labels.straight_pair (A.cyclic U x) i (by rw [List.length_append];omega)
  rw [List.getElem_append_left (by omega),List.getElem_append_left h] at k
  have last : (w.1.take (i+1)).getLastD 0 = w.1[i] := by
    rw [List.take_succ_eq_append_getElem (by omega),List.getLastD_concat]
  rw [List.take_succ_eq_append_getElem h]
  rcases Labels.next_choices _ _ _ k with z|z
  · exact ⟨false,by rw [extend,last,z]⟩
  · exact ⟨true,by rw [extend,last,z]⟩

end TwentyTwo.Framed.Trim
