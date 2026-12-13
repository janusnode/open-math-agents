import G22Rules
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
# Interpreting the certificate

A label word now acts on vertices. All certificate operations preserve
the property of acting as the identity on every vertex.
-/
namespace TwentyTwo.Labels

variable {V : Type} {d : Bool} {f : Letter → V → V} {w : Word}

def Inverts (d : Bool) (f : Letter → V → V) := ∀ i x, f (back d i) (f i x) = x

def follow (f : Letter → V → V) : Word → V → V
  | [], x => x
  | i::v, x => follow f v (f i x)

def Closed (f : Letter → V → V) (w : Word) := ∀ x, follow f w x = x

lemma follow_append (f : Letter → V → V) (u v : Word) (x : V) :
    follow f (u++v) x = follow f v (follow f u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (f i x)

lemma follow_inverse (hi : Inverts d f) (w : Word) (x : V) :
    follow f (inverse d w) (follow f w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [show inverse d (i::t) = inverse d t ++ [back d i] by simp [inverse],
      follow_append,show follow f (i::t) x = follow f t (f i x) from rfl,ih]
    exact hi i x

lemma Closed.inverse (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.inverse d w) := by
  intro x
  simpa only [h x] using follow_inverse hi w x

lemma Closed.append {u v : Word} (hu : Closed f u) (hv : Closed f v) :
    Closed f (u++v) := by
  intro x
  rw [follow_append,hu x,hv x]

lemma Closed.rotate (hi : Inverts d f) (h : Closed f w) (k : ℕ) :
    Closed f (w.rotate k) := by
  suffices hswap : ∀ a b : Word, Closed f (a++b) → Closed f (b++a) by
    rw [List.rotate_eq_drop_append_take_mod]
    apply hswap
    rwa [List.take_append_drop]
  intro a b hab x
  have hj : Function.Injective (follow f b) :=
    Function.LeftInverse.injective (follow_inverse hi b)
  apply hj
  rw [follow_append]
  simpa only [follow_append] using hab (follow f b x)

lemma follow_free (hi : Inverts d f) (w : Word) (x : V) :
    follow f (free d w) x = follow f w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [follow,← ih,free]
    cases free d t with
    | nil => rfl
    | cons j s =>
      by_cases hj : back d i = j
      · subst j
        simp only [if_true,follow,hi i x]
      · simp only [if_neg hj,follow]

lemma Closed.free (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.free d w) := by
  intro x
  rw [follow_free hi,h x]

lemma Closed.norm (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.norm d w) :=
  (((h.free hi).rotate hi _).free hi)

lemma Closed.variant (hi : Inverts d f) (h : Closed f w) (k : ℕ) :
    Closed f (Labels.variant d w k) := by
  apply Closed.rotate hi
  split
  · exact h
  · exact h.inverse hi

lemma Closed.step {u : Word} (hi : Inverts d f) (h : Closed f w)
    (hu : Closed f u) (k : ℕ) : Closed f (Labels.step d w u k) := by
  unfold Labels.step
  split
  · exact hu
  · apply Closed.norm hi
    refine Closed.append (Closed.rotate hi ?_ _) (h.variant hi _)
    split
    · exact hu
    · exact hu.inverse hi

lemma Closed.result (hi : Inverts d f) (h : Closed f w) (z : ℕ) :
    Closed f (Labels.result d w z) :=
  h.step hi (h.step hi (h.step hi (h.step hi h _) _) _) _

lemma follow_rename (f : Letter → V → V) (π : Letter → Letter) (v : Word) (x : V) :
    follow (fun i => f (π i)) v x = follow f (v.map π) x := by
  induction v generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (f (π i) x)

lemma perm_inj : ∀ (d : Bool) (r : Fin 6) (i j : Letter), perm d r i = perm d r j → i = j :=
  by decide

lemma perm_back : ∀ (d : Bool) (r : Fin 6) (i : Letter),
    perm d r (back d i) = back d (perm d r i) := by decide

lemma next_choices : ∀ (d : Bool) (i j : Letter), back d i ≠ j →
    next d i false = j ∨ next d i true = j := by decide

lemma back_back : ∀ (d : Bool) (i : Letter), back d (back d i) = i := by decide

end TwentyTwo.Labels
