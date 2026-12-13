import FramePlay
import ContactCheck22

/-! A common subpath determines all of its lifted labels up to one
simultaneous switch of frame. At a maximal subpath the adjacent labels
on both sides must disagree in that same frame. -/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Framed.Chart
open TwentyTwo.Labels (Letter Word seq seq_succ)
open TwentyTwo.Star (Petal Contact Possible)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {A B C : Ring V} {w v m : Tagged} {a b : F}
  {i j : Fin 22} {d x y p q k : ℕ}

def fits (w v : Tagged) (p q k : ℕ) (e : Bool) : Bool :=
  decide (letAt w (p-1) ≠ change e (letAt v (q-1)) ∧
    letAt w (p+k) ≠ change e (letAt v (q+k))) &&
  (List.range k).all fun j => decide (letAt w (p+j) = change e (letAt v (q+j)))

def refuse (w v : Tagged) (p q k : ℕ) := !fits w v p q k false && !fits w v p q k true

lemma Play.matches (H : Play G f R π w a B) (K : Play G f R π v b C)
    (U : Uniform G t f R π) (F2 : Fiber R π)
    (hp : 0<p ∧ p+k<22) (hq : 0<q ∧ q+k<22)
    (along : ∀ j : ℕ, j≤k → B (↑p+↑j) = C (↑q+↑j))
    (before : B (↑p-1) ≠ C (↑q-1))
    (after : B (↑(p+k)+1) ≠ C (↑(q+k)+1)) :
    refuse w v p q k = false := by
  have eq (j : ℕ) (hj : j ≤ k) :
      π (seq f w.1 a (p+j)) = π (seq f v.1 b (q+j)) := by
    rw [← H.atN _ (by omega),← K.atN _ (by omega),Nat.cast_add,Nat.cast_add]
    exact along _ hj
  obtain ⟨e,he⟩ := F2 _ _ (eq 0 (by omega))
  have path (j : ℕ) (hj : j ≤ k) :
      seq f w.1 a (p+j) = swap R e (seq f v.1 b (q+j)) ∧
      ∀ i, i<j → letAt w (p+i)=change e (letAt v (q+i)) := by
    induction j with
    | zero => exact ⟨he,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ j ih =>
      obtain ⟨prev,rest⟩ := ih (by omega)
      have now := eq (j+1) hj
      rw [← Nat.add_assoc,← Nat.add_assoc,H.edge _ (by omega),K.edge _ (by omega)] at now
      have z : letAt w (p+j)=change e (letAt v (q+j)) := by
        apply U.inj (seq f w.1 a (p+j))
        change π (f _ _) = π (f _ _)
        rw [now,prev,U.switch,U.forget]
      refine ⟨?_,fun i hi => ?_⟩
      · rw [← Nat.add_assoc,← Nat.add_assoc,H.edge _ (by omega),K.edge _ (by omega),z,prev,U.switch]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · exact rest _ lt
        exact z
  obtain ⟨last,steps⟩ := path k le_rfl
  have fit : fits w v p q k e = true := by
    rw [fits,Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨?_,?_⟩,List.all_eq_true.mpr
      (fun i hi => decide_eq_true (steps _ (List.mem_range.mp hi)))⟩
    · intro l
      apply before
      have prev (z : Letter) : bar (change e z) = change e (bar z) :=
        (by decide : ∀ ε z, bar (change ε z) = change ε (bar z)) e z
      have d := H.before U (p-1) (by omega)
      have g := K.before U (q-1) (by omega)
      rw [Nat.sub_add_cancel hp.1,Star.castDiff hp.1,Nat.cast_one] at d
      rw [Nat.sub_add_cancel hq.1,Star.castDiff hq.1,Nat.cast_one] at g
      change seq f w.1 a p=swap R e (seq f v.1 b q) at he
      rw [d,g,l,prev,he,U.switch,U.forget]
    intro r
    apply after
    rw [H.after _ hp.2,K.after _ hq.2,r,last,U.switch,U.forget]
  cases e <;> simp [refuse,fit]

def noMatch (t : Bool) (w v : Tagged) (x : ℕ) : Star.Query := fun p q k u =>
  if u then refuse w (inverse t v) (x+p) q k
  else refuse w v (x+p) (22-(q+k)) k

def noHit (t : Bool) (w v : Tagged) (x y d : ℕ) :=
  Star.testContacts x y d (noMatch t w v x)

lemma Play.matched (H : Play G f R π w a B) (K : Play G f R π v b C)
    (U : Uniform G t f R π) (F2 : Fiber R π) {u : Bool}
    (h : Possible x y d p q k u) (r : Contact B C x y p q k u) :
    noMatch t w v x p q k u = false := by
  obtain ⟨pp,pq,pk,_,_,xp,yq,_⟩ := h
  obtain ⟨along,left,right⟩ := r
  cases u
  · have z : (↑(22-(q+k)) : Fin 22) = -↑(q+k) := by
      rw [Star.castDiff (by omega), Star.c22, zero_sub]
    apply H.matches K U F2 (p:=x+p) (q:=22-(q+k)) (k:=k) ⟨by omega,xp⟩ ⟨by omega,by omega⟩
    · intro j hj
      rw [z]
      exact along j hj
    · rw [z]
      exact left
    · rw [show 22-(q+k)+k=22-q by omega,Star.castDiff (by omega),Star.c22,zero_sub]
      exact right
  · apply H.matches (K.flip U) U F2 (p:=x+p) (q:=q) (k:=k) ⟨by omega,xp⟩ ⟨pq,by omega⟩
    · intro j hj
      rw [TwentyTwo.flip,show -(↑q+↑j : Fin 22) = -↑q-↑j by abel]
      exact along j hj
    · rw [TwentyTwo.flip,show -(↑q-1 : Fin 22) = -↑q+1 by abel]
      exact left
    · rw [TwentyTwo.flip,show -(↑(q+k)+1 : Fin 22) = -↑(q+k)-1 by abel]
      exact right

lemma Play.apart [Fintype V] [DecidableRel G.Adj] (H : Play G f R π w a B)
    (K : Play G f R π v b C) (U : Uniform G t f R π) (F2 : Fiber R π)
    (l : Petal G A i x B) (r : Petal G A j y C)
    (hg : Girth G) (hd : ∀ v, G.degree v=3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+d)) (sep : 0<d ∧ x+y+d<22)
    (ok : noHit t w v x y d = true) : ∀ u z, B u ≠ C z := by
  intro u z e
  obtain ⟨p,q,k,b,h,m⟩ := l.contact r hg hd odd no32 gap sep ⟨u,z,e⟩
  have a := h.checked sep.2 (F:=noMatch t w v x) ok
  rw [H.matched K U F2 h m] at a
  contradiction
end TwentyTwo.Framed.Chart
