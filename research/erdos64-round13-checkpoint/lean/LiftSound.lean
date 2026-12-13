import G22Geometry
import LiftRules
/-!
# Transport and cancellation on frames

The action of the matching letter squares to a simultaneous frame change
at its endpoints when t is true. The two nonmatching letters are mutually
inverse. The projection to the graph forgets only the choice of frame.
-/
namespace TwentyTwo.Framed
open SimpleGraph Function
open TwentyTwo.Labels (Word Letter follow follow_append)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w u : Tagged}

def swap (R : F → F) (e : Bool) (x : F) : F := if e then R x else x
def Closed (f : Letter → F → F) (R : F → F) (w : Tagged) :=
  ∀ x, follow f w.1 x = swap R w.2 x

structure Uniform (G : SimpleGraph V) (t : Bool) (f : Letter → F → F)
    (R : F → F) (π : F → V) : Prop where
  invol : ∀ x, R (R x) = x
  free : ∀ x, R x ≠ x
  proj : ∀ x, π (R x) = π x
  inj : ∀ x, Injective (fun i => π (f i x))
  adj : ∀ x i, G.Adj (π x) (π (f i x))
  inv : ∀ i x, f (bar i) (f i x) = swap R (tag t i) x
  commute : ∀ i x, f (bar i) (R x) = R (f i x)
  transport : ∀ (v : Word) x, π (follow f v x) = π x → ∃ e, Closed f R (v,e)

lemma bar_bar (i : Letter) : bar (bar i)=i := Labels.back_back true i

lemma Uniform.switch (U : Uniform G t f R π) (i : Letter) (x : F) (e : Bool) :
    f (change e i) (swap R e x) = swap R e (f i x) := by
  cases e
  · rfl
  exact U.commute i x

lemma Uniform.xor (U : Uniform G t f R π) (a b : Bool) (x : F) :
    swap R (a ^^ b) x = swap R a (swap R b x) := by
  cases a <;> cases b <;> first | rfl | exact (U.invol x).symm

lemma Uniform.twice (U : Uniform G t f R π) (e : Bool) (x : F) :
    swap R e (swap R e x) = x := by
  cases e
  · rfl
  exact U.invol x

lemma Uniform.forget (U : Uniform G t f R π) (e : Bool) (x : F) :
    π (swap R e x) = π x := by
  cases e
  · rfl
  exact U.proj x

lemma Uniform.conj (U : Uniform G t f R π) (e : Bool) (v : Word) (x : F) :
    follow f (twist e v) (swap R e x) = swap R e (follow f v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih => rw [twist,List.map_cons,follow,U.switch,← twist,ih];rfl

lemma Uniform.mirror_follow (U : Uniform G t f R π) (e : Bool) (v : Word) (x : F) :
    follow f (twist e v) x = swap R e (follow f v (swap R e x)) := by
  rw [← U.conj,U.twice]

lemma Uniform.inverse_follow (U : Uniform G t f R π) (v : Word) (e : Bool) (x : F) :
    let z := inverseAux t v e
    follow f z.1 (swap R e (follow f v x)) = swap R z.2 x := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    simp only [inverseAux,follow_append,follow]
    rw [ih,U.switch,U.inv,U.xor]

lemma Uniform.injective (U : Uniform G t f R π) (v : Word) : Injective (follow f v) := by
  intro x y h
  have a := U.inverse_follow v false x
  dsimp only at a
  rw [h,U.inverse_follow] at a
  exact (U.twice _ x).symm.trans ((congrArg (swap R _) a.symm).trans (U.twice _ y))

lemma Closed.inverse (h : Closed f R w) (U : Uniform G t f R π) : Closed f R (inverse t w) := by
  intro x
  have e := U.inverse_follow w.1 w.2 x
  rw [h,U.twice] at e
  exact e

lemma Closed.mirror (h : Closed f R w) (U : Uniform G t f R π) : Closed f R (mirror w) := by
  intro x
  change follow f (twist true w.1) x = swap R w.2 x
  rw [U.mirror_follow,h,← U.xor, Bool.xor_comm,U.xor,U.twice]

lemma Closed.join (h : Closed f R w) (U : Uniform G t f R π) (p : Closed f R u) :
    Closed f R (join w u) := by
  intro x
  change follow f (w.1 ++ u.1) x = swap R (w.2 ^^ u.2) x
  rw [follow_append,h,p,Bool.xor_comm,U.xor]

lemma Closed.rotate (h : Closed f R w) (U : Uniform G t f R π) (j : ℕ) :
    Closed f R (rotate w j) := by
  intro x
  have eq (y : F) :
      follow f (w.1.drop j) (follow f (w.1.take j) y) = swap R w.2 y := by
    rw [← follow_append,List.take_append_drop,h]
  change follow f (w.1.drop j ++ twist w.2 (w.1.take j)) x = swap R w.2 x
  rw [follow_append,U.mirror_follow]
  apply congrArg
  apply U.injective (w.1.drop j)
  rw [eq,U.twice]

lemma Uniform.push_follow (U : Uniform G t f R π) (i : Letter) (v : Tagged) (x : F) :
    swap R (push t i v).2 (follow f (push t i v).1 x) =
    swap R v.2 (follow f v.1 (f i x)) := by
  rcases v with ⟨_|⟨j,v⟩,e⟩
  · rfl
  by_cases h : bar i = j
  · subst j
    simp only [push,if_true,follow,U.inv]
    rw [U.mirror_follow,U.xor,U.twice]
  · simp only [push,if_neg h,follow]

lemma Uniform.free_follow (U : Uniform G t f R π) (v : Word) (e : Bool) (x : F) :
    let z := freeAux t v e
    swap R z.2 (follow f z.1 x) = swap R e (follow f v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    simp only [freeAux,U.push_follow,follow,ih]

lemma Closed.free (h : Closed f R w) (U : Uniform G t f R π) :
    Closed f R (Framed.free t w) := by
  intro x
  have e : swap R (Framed.free t w).2 (follow f (Framed.free t w).1 x) = swap R w.2 (follow f w.1 x) :=
    U.free_follow _ _ _
  rw [h,U.twice] at e
  exact (U.twice _ _).symm.trans (congrArg (swap R _) e)

lemma Closed.norm (h : Closed f R w) (U : Uniform G t f R π) :
    Closed f R (norm t w) :=
  (((h.free U).rotate U _).free U)

end TwentyTwo.Framed
