import LiftReduction
import Contact22

/-! A projected 22-cycle with the choices of frame remembered along it.
One bit records the possible switch between the final and initial frames. -/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Framed.Chart
open TwentyTwo.Labels (Letter Word seq seq_succ)
open TwentyTwo.Star (Petal Contact Possible)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {A B C : Ring V} {w v m : Tagged} {a b : F}
  {i j : Fin 22} {d x y p q k : ℕ}

def letAt (w : Tagged) (n : ℕ) : Letter := w.1[n]?.getD 0
def prior (w : Tagged) := change w.2 (letAt w 21)

structure Play (G : SimpleGraph V) (f : Letter → F → F) (R : F → F) (π : F → V)
    (w : Tagged) (a : F) (A : Ring V) : Prop where
  chart : Face G f R π w
  atN : ∀ n : ℕ, n ≤ 22 → A ↑n = π (seq f w.1 a n)

lemma play (H : Face G f R π w) (U : Uniform G t f R π) (a : F) :
    ∃ A, Play G f R π w a A := by
  refine ⟨fun i => trace f π w.1 a i.val,H,?_⟩
  intro n hn
  rw [Fin.val_natCast]
  rcases hn.eq_or_lt with rfl|l
  · rw [Nat.mod_self]
    exact (show trace f π w.1 a 22 = π a from H.len ▸ H.closed.finish U a).symm
  · rw [Nat.mod_eq_of_lt l]
    rfl

namespace Play
lemma val (H : Play G f R π w a A) (j : Fin 22) :
    A j = trace f π w.1 a j.val := by simpa [trace] using H.atN j.val j.isLt.le

lemma good (H : Play G f R π w a A) : Good G A := by
  have z : A = fun j => trace f π w.1 a j.val := funext H.val
  rw [z]
  exact H.chart.good a

lemma shift (H : Play G f R π w a A) (U : Uniform G t f R π) (i : Fin 22) :
    Play G f R π (rotate w i.val) (seq f w.1 a i.val) (atIndex A i) := by
  refine ⟨H.chart.rotate U _ i.isLt,fun n hn => ?_⟩
  rw [atIndex,add_comm,H.val]
  exact (H.chart.closed.along U H.chart.len a i n hn).symm

lemma flip (H : Play G f R π w a A) (U : Uniform G t f R π) :
    Play G f R π (inverse t w) a (TwentyTwo.flip A) := by
  refine ⟨H.chart.inverse U,fun n hn => ?_⟩
  change A (-↑n) = trace f π (inverse t w).1 a n
  rw [H.chart.closed.reverse_trace U a n (by rw [H.chart.len];exact hn),H.chart.len,
    ← show (↑(22-n) : Fin 22) = -↑n by rw [Star.castDiff hn,Star.c22,zero_sub]]
  exact H.atN _ (by omega)

lemma edge (H : Play G f R π w a A) (n : ℕ) (hn : n < 22) :
    seq f w.1 a (n+1) = f (letAt w n) (seq f w.1 a n) := by
  have lt : n < w.1.length := hn.trans_eq H.chart.len.symm
  rw [seq_succ f a _ lt,letAt,List.getElem?_eq_getElem lt]
  rfl

lemma after (H : Play G f R π w a A) (n : ℕ) (hn : n < 22) :
    A (↑n+1) = π (f (letAt w n) (seq f w.1 a n)) := by
  rw [← Nat.cast_succ,H.atN _ hn,H.edge _ hn]

lemma before (H : Play G f R π w a A) (U : Uniform G t f R π) (n : ℕ) (hn : n<22) :
    A ↑n = π (f (bar (letAt w n)) (seq f w.1 a (n+1))) := by
  rw [H.atN _ hn.le,H.edge _ hn,U.inv,U.forget]

lemma left (H : Play G f R π w a A) (U : Uniform G t f R π) :
    A 21 = π (f (bar (prior w)) a) := by
  have endp : seq f w.1 a 22=swap R w.2 a := by
    rw [seq,List.take_of_length_le H.chart.len.le]
    exact H.chart.closed _
  have h := H.before U 21 (by decide)
  rw [show 21+1=22 by rfl,endp,
    show bar (letAt w 21)=change w.2 (bar (prior w)) from
      (by decide : ∀ e i, bar i = change e (bar (change e i))) _ _,U.switch,U.forget] at h
  exact h

def attaches (w v : Tagged) (x : ℕ) : Bool :=
  decide (0<x ∧ x≤11 ∧ prior w ≠ prior v ∧ letAt w x ≠ letAt v x ∧
    w.1.take x = v.1.take x)

lemma petal (H : Play G f R π w a A) (U : Uniform G t f R π) (i : Fin 22)
    (K : Face G f R π v) (h : attaches (rotate w i.val) v x = true) :
    ∃ b B, Play G f R π v b B ∧ Petal G A i x B := by
  let b := seq f w.1 a i.val
  obtain ⟨B,D⟩ := play K U b
  have E := H.shift U i
  obtain ⟨px,lx,ne,nx,eq⟩ := of_decide_eq_true h
  have same (j : ℕ) (h : j ≤ x) :
      seq f v.1 b j = seq f (rotate w i.val).1 b j := by
    have e := congrArg (List.take j) eq
    rw [List.take_take,List.take_take,min_eq_left h] at e
    rw [seq,seq,e]
  refine ⟨b,B,D,H.good,D.good,px,lx,?_,?_,?_⟩
  · intro j hj
    rw [D.atN j (by omega),same j hj,← E.atN j (by omega),atIndex,add_comm]
  · rw [show i-1=21+i from (by decide : ∀ i : Fin 22, i-1=21+i) _]
    change B 21 ≠ atIndex A i 21
    rw [D.left U,E.left U]
    exact fun eq => ne (by simpa only [bar_bar] using congrArg bar (U.inj b eq.symm))
  · rw [show i+↑x+1=↑x+1+i by abel]
    change B (↑x+1) ≠ atIndex A i (↑x+1)
    rw [D.after x (by omega),E.after x (by omega),same _ le_rfl]
    exact fun eq => nx (U.inj _ eq.symm)
end Play
end TwentyTwo.Framed.Chart
