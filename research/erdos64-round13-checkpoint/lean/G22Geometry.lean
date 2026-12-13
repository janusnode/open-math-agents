import G22Sound
import TwentyTwoBase

/-!
# Forbidden relations

Straight relations shorter than the girth are impossible. A cyclically
straight relation of length thirty-two gives a simple cycle, since the
shorter of the two arcs between a repeated vertex has length at most sixteen.
-/
namespace TwentyTwo.Labels
open SimpleGraph Function

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w : Word}

lemma straight_pair (h : straight d w = true) (i : ℕ) (hi : i+1 < w.length) :
    back d w[i] ≠ w[i+1] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      rw [straight,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero => exact h.1
      | succ j =>
        exact ih h.2 j (by simpa using hi)

def seq (f : Letter → V → V) (w : Word) (x : V) (i : ℕ) :=
  follow f (w.take i) x

lemma seq_succ (f : Letter → V → V) (x : V) (i : ℕ) (h : i < w.length) :
    seq f w x (i+1) = f w[i] (seq f w x i) := by
  simp only [seq,List.take_succ_eq_append_getElem h,follow_append,follow]

lemma path_of_straight (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (x : V) (h : straight d w = true) : Path G (seq f w x) w.length := by
  constructor
  · intro i him
    rw [seq_succ f x i him]
    exact adj _ _
  · intro i him he
    apply straight_pair h i him
    apply hf (seq f w x (i+1))
    change f _ _ = f _ _
    rw [← seq_succ f x (i+1) him,seq_succ f x i (by omega),hi]
    exact he

lemma cycle_of_thirtyTwo {p : ℕ → V} (hg : Girth G) (hp : Path G p 33)
    (h0 : p 32 = p 0) (h1 : p 33 = p 1) : cycleGraph 32 ⊑ G := by
  let c : Fin 32 → V := fun i => p i.val
  have reduce (k : ℕ) (hk : k < 34) : p (k%32) = p k := by
    by_cases h : k < 32
    · rw [Nat.mod_eq_of_lt h]
    rcases (show k=32 ∨ k=33 by omega) with rfl|rfl
    · exact h0.symm
    · exact h1.symm
  have hs (i : Fin 32) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,show (1 : Fin 32).val = 1 by rfl,reduce _ (by omega)]
    exact hp.step i.val (by omega)
  have hn (i : Fin 32) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2 : Fin 32).val = 2 by rfl,reduce _ (by omega)]
    exact hp.nb i.val (by omega)
  exact makeCycle c (shortRing hg c hs hn (by decide)) hs

lemma no_bad (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (hw : Closed f w) : bad d w ≠ true := by
  intro h
  unfold bad at h
  split at h
  next hlen =>
    have hp := path_of_straight hf adj hi x h
    have h33 : (w ++ w.take 1).length = 33 := by simp [hlen]
    rw [h33] at hp
    apply h32
    apply cycle_of_thirtyTwo hg hp
    · simp only [seq,← hlen,List.take_left,List.take_zero,follow]
      exact hw x
    · simp only [seq,← h33,List.take_length,follow_append,hw x,
        List.take_append_of_le_length (show 1 ≤ w.length by omega)]
  next =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := path_of_straight hf adj hi x h.2
    apply hp.ne hg h.1.1 h.1.2
    simp only [seq,List.take_zero,List.take_length,follow,hw x]

structure Uniform (G : SimpleGraph V) (d : Bool) (f : Letter → V → V) : Prop where
  inj : ∀ x, Injective (fun i => f i x)
  adj : ∀ x i, G.Adj x (f i x)
  trans : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z)
  inv : Inverts d f

lemma Uniform.rename (U : Uniform G d f) (r : Fin 6) :
    Uniform G d (fun i => f (perm d r i)) := by
  constructor
  · intro x i j e
    exact perm_inj d _ i j (U.inj x e)
  · exact fun x i => U.adj _ _
  · intro x y
    obtain ⟨g,he,hm⟩ := U.trans x y
    exact ⟨g,he,fun i v => hm (perm d r i) v⟩
  · intro i x
    simp only [perm_back]
    exact U.inv _ _

lemma Uniform.transport (U : Uniform G d f) (x : V) (h : follow f w x = x) : Closed f w := by
  intro y
  obtain ⟨g,rfl,hg⟩ := U.trans x y
  have comm (u : Word) (z : V) : g (follow f u z) = follow f u (g z) := by
    induction u generalizing z with
    | nil => rfl
    | cons i t ih => simp only [follow,ih,hg]
  rw [← comm,h]

end TwentyTwo.Labels
