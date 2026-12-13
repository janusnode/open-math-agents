import LiftCollision
import TwentyTwoHover
/-!
# Shortest cycles carried by frames

A face records the projected simple 22-cycle at every starting frame.
Relabelling by frame reversal, changing the starting point, and traversing
the cycle backwards preserve that property.
-/
namespace TwentyTwo.Framed
open SimpleGraph Function
open Fin.NatCast
open TwentyTwo.Labels (Word Letter follow follow_append seq)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged}

structure Face (G : SimpleGraph V) (f : Letter → F → F) (R : F → F)
    (π : F → V) (w : Tagged) : Prop where
  len : w.1.length = 22
  closed : Closed f R w
  good : ∀ x, Good G (fun i => trace f π w.1 x i.val)

lemma Uniform.surjective_step (U : Uniform G t f R π) (i : Letter) : Surjective (f i) := by
  intro y
  refine ⟨f (bar i) (swap R (tag t (bar i)) y),?_⟩
  have e := U.inv (bar i) (swap R (tag t (bar i)) y)
  rwa [bar_bar,U.twice] at e

lemma Uniform.onto (U : Uniform G t f R π) (v : Word) : Surjective (follow f v) := by
  induction v with
  | nil => exact surjective_id
  | cons i v ih => exact ih.comp (U.surjective_step i)

lemma Uniform.makeFace (U : Uniform G t f R π) (hg : Girth G)
    (s : w.1.length=22) (c : Closed f R w) (h : cyclic w = true) :
    Face G f R π w := by
  refine ⟨s,c,?_⟩
  intro x
  obtain ⟨step,nb⟩ := c.ring U s x h
  exact ⟨shortRing hg _ step nb (fun i j _ => .inl (j-i).isLt),step⟩

lemma Face.cyclic (A : Face G f R π w) (U : Uniform G t f R π) (x : F) :
    Framed.cyclic w = true := by
  let p := fun i : Fin 22 => trace f π w.1 x i.val
  apply A.closed.simple_cyclic (p:=p) U (by decide : 3 ≤ 22) A.len 0 x
  · intro j hj
    dsimp only [p]
    rw [zero_add,Fin.val_natCast]
    rcases lt_or_eq_of_le hj with lt|eq
    · rw [Nat.mod_eq_of_lt lt]
    rw [eq,Nat.mod_self,← A.len,A.closed.finish U]
  · intro j hj m
    obtain ⟨pos,i,e⟩ := m
    have z := (A.good x).inj e
    have z0 : (j : Fin 22) = 0 := add_left_cancel (z.trans (add_zero i).symm)
    have val := congrArg Fin.val z0
    rw [Fin.val_natCast,Nat.mod_eq_of_lt hj,Fin.val_zero] at val
    omega

lemma Face.mirror (A : Face G f R π w) (U : Uniform G t f R π) :
    Face G f R π (Framed.mirror w) := by
  refine ⟨by simp [Framed.mirror,twist,A.len],A.closed.mirror U,?_⟩
  intro x
  have eq : (fun i : Fin 22 => trace f π (Framed.mirror w).1 x i.val) =
      fun i => trace f π w.1 (swap R true x) i.val := by
    funext i
    simp only [trace,seq,Framed.mirror,twist,← List.map_take]
    rw [← twist,U.mirror_follow,U.forget]
  rw [eq]
  exact A.good _

lemma Face.rotate (A : Face G f R π w) (U : Uniform G t f R π) (j : ℕ)
    (hj : j < 22) : Face G f R π (Framed.rotate w j) := by
  refine ⟨(rotate_length _ _).trans A.len,A.closed.rotate U j,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := U.onto (w.1.take j) x
  let r : Fin 22 := ⟨j,hj⟩
  have eq : (fun i : Fin 22 =>
      trace f π (Framed.rotate w j).1 (follow f (w.1.take j) y) i.val) =
      fun i => trace f π w.1 y (r+i).val := by
    funext i
    simpa [r,seq] using A.closed.along U A.len y r i.val i.isLt.le
  rw [eq]
  exact ⟨(A.good y).inj.comp (add_right_injective r),fun i =>
    by simpa only [add_assoc] using (A.good y).step (r+i)⟩

lemma inverse_length (t : Bool) (v : Word) (e : Bool) :
    (inverseAux t v e).1.length = v.length := by
  induction v <;> simp_all [inverseAux]

lemma inv_append (t : Bool) (u v : Word) (e : Bool) :
    let b := inverseAux t v e
    let a := inverseAux t u b.2
    inverseAux t (u ++ v) e = (b.1 ++ a.1,a.2) := by
  induction u with
  | nil => simp [inverseAux]
  | cons i u h => simp only [List.cons_append,inverseAux,h,List.append_assoc]

lemma Closed.reverse_trace (h : Closed f R w) (U : Uniform G t f R π)
    (x : F) (i : ℕ) (hi : i ≤ w.1.length) :
    trace f π (Framed.inverse t w).1 x i = trace f π w.1 x (w.1.length-i) := by
  let u := w.1.take (w.1.length-i)
  let v := w.1.drop (w.1.length-i)
  have eq : u ++ v = w.1 := List.take_append_drop _ _
  have l : (inverseAux t v w.2).1.length = i := by
    rw [inverse_length,List.length_drop];omega
  have r : (Framed.inverse t w).1 = (inverseAux t v w.2).1 ++
      (inverseAux t u (inverseAux t v w.2).2).1 := by
    have a := inv_append t u v w.2
    dsimp only at a
    rw [eq] at a
    exact congrArg Prod.fst a
  have b := U.inverse_follow v w.2 (follow f u x)
  dsimp only at b
  rw [← follow_append,eq,h,U.twice] at b
  rw [trace,seq,r,← l,List.take_left,b,U.forget,l]
  rfl

lemma Face.inverse (A : Face G f R π w) (U : Uniform G t f R π) :
    Face G f R π (Framed.inverse t w) := by
  refine ⟨(inverse_length _ _ _).trans A.len,A.closed.inverse U,?_⟩
  intro x
  have eq : (fun i : Fin 22 => trace f π (Framed.inverse t w).1 x i.val) =
      flip (fun i => trace f π w.1 x i.val) := by
    funext i
    rw [A.closed.reverse_trace U _ _ (by rw [A.len];exact i.isLt.le),flip,Fin.val_neg]
    split
    next h =>
      rw [h,Fin.val_zero,Nat.sub_zero,A.closed.finish U]
    next => rw [A.len]
  rw [eq]
  exact (A.good x).flip

end TwentyTwo.Framed
