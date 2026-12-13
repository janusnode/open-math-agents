import LiftSound
namespace TwentyTwo.Framed
open SimpleGraph Function
open TwentyTwo.Labels (Word Letter follow follow_append seq seq_succ straight)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged}

def trace (f : Letter → F → F) (π : F → V) (v : Word) (x : F) (i : ℕ) :=
  π (seq f v x i)

lemma Uniform.walk (U : Uniform G t f R π) (v : Word) (x : F)
    (s : straight true v = true) : Path G (trace f π v x) v.length := by
  constructor
  · intro i h
    rw [trace,trace,seq_succ f x i h]
    exact U.adj _ _
  · intro i h eq
    apply Labels.straight_pair s i h
    apply U.inj (seq f v x (i+1))
    change π (f (bar _) _) = π (f _ _)
    rw [← seq_succ f x (i+1) h, seq_succ f x i (by omega),U.inv,U.forget]
    exact eq

lemma Uniform.straight_of_walk (U : Uniform G t f R π) {v : Word} {x : F}
    (s : ∀ i, i+1 < v.length → trace f π v x i ≠ trace f π v x (i+2)) :
    straight true v = true := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    cases v with
    | nil => rfl
    | cons j l =>
      rw [straight,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · intro e
        apply s 0 (by simp)
        change π x = π (f j (f i x))
        rw [← e]
        exact ((congrArg π (U.inv i x)).trans (U.forget _ _)).symm
      · apply ih (x:=f i x)
        intro k hk
        exact s (k+1) (by simp; simp at hk;omega)

def stretch (w : Tagged) := w.1 ++ twist w.2 (w.1.take 1)

lemma stretch_length (s : 0 < w.1.length) :
    (stretch w).length = w.1.length+1 := by
  simp only [stretch, List.length_append, twist,List.length_map,List.length_take,
    min_eq_left (show 1 ≤ w.1.length by omega)]

lemma stretch_left (x : F) (i : ℕ) (hi : i ≤ w.1.length) :
    trace f π (stretch w) x i = trace f π w.1 x i := by
  simp only [trace,seq,stretch,List.take_append_of_le_length hi]

lemma Closed.finish (h : Closed f R w) (U : Uniform G t f R π) (x : F) :
    trace f π w.1 x w.1.length = trace f π w.1 x 0 := by
  simp only [trace,seq,List.take_length,List.take_zero,follow,h x,U.forget]

lemma Closed.wrap (h : Closed f R w) (U : Uniform G t f R π) (x : F) (s : 0 < w.1.length) :
    trace f π (stretch w) x (w.1.length + 1) = trace f π w.1 x 1 := by
  rw [trace,seq,← stretch_length s,List.take_length,stretch,follow_append,h,U.conj,U.forget]
  rfl

lemma Uniform.no_bad (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (h : Closed f R w) : bad w ≠ true := by
  intro hb
  unfold bad at hb
  split at hb
  next h0 =>
    have he := h x
    rw [hb,List.length_eq_zero_iff.mp h0] at he
    exact U.free x he.symm
  next h0 =>
    have hs : 0 < w.1.length := by omega
    split at hb
    next hlen =>
      have hp := U.walk (stretch w) x hb
      rw [stretch_length hs,hlen] at hp
      apply h32
      apply Labels.cycle_of_thirtyTwo hg hp
      · rw [← hlen,stretch_left x _ le_rfl,h.finish U,stretch_left x 0 (by omega)]
      · rw [show 33 = w.1.length + 1 by omega,h.wrap U _ hs,stretch_left x 1 (by omega)]
    next =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at hb
      exact (U.walk w.1 x hb.2).ne hg hs hb.1 (h.finish U x).symm

end TwentyTwo.Framed
