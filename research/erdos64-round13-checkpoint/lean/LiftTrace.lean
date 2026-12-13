import LiftWalk
/-!
# Following a word across the frame change at its end
-/
namespace TwentyTwo.Framed
open SimpleGraph Function
open Fin.NatCast
open TwentyTwo.Labels (Word Letter follow follow_append seq)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged} {n : ℕ} [NeZero n]

lemma rotate_length (v : Tagged) (j : ℕ) : (rotate v j).1.length = v.1.length := by
  simp only [rotate,twist,List.length_append,List.length_drop,List.length_map,List.length_take]
  omega

lemma Closed.along (h : Closed f R w) (U : Uniform G t f R π)
    (s : w.1.length=n) (x : F) (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    trace f π (Framed.rotate w i.val).1 (seq f w.1 x i.val) k =
      trace f π w.1 x (i+↑k : Fin n).val := by
  have ht : (w.1.drop i.val).length = n-i.val := by rw [List.length_drop,s]
  have offset : (i+↑k : Fin n).val=(i.val+k)%n := by rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  unfold trace seq
  rw [offset]
  by_cases short : i.val+k<n
  · rw [Nat.mod_eq_of_lt short]
    dsimp only [Framed.rotate]
    rw [List.take_append_of_le_length (by omega : k ≤ (w.1.drop i.val).length), ← follow_append]
    have l : w.1.take i.val ++ (w.1.drop i.val).take k = w.1.take (i.val+k) := by
      have a := List.take_append_drop i.val (w.1.take (i.val+k))
      rw [List.take_take,min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left] at a
      exact a
    rw [l]
  · have off : i.val+k-n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt off]
    dsimp only [Framed.rotate]
    rw [List.take_append, List.take_of_length_le (show (w.1.drop i.val).length ≤ k by omega),
      ht,show k-(n-i.val)=i.val+k-n by omega, follow_append,← follow_append f (w.1.take i.val) (w.1.drop i.val),
      List.take_append_drop,h]
    have ht' : (twist w.2 (w.1.take i.val)).take (i.val+k-n) =
        twist w.2 (w.1.take (i.val+k-n)) := by
      rw [twist,← List.map_take,List.take_take,min_eq_left (by omega)]
      rfl
    rw [ht',U.conj,U.forget]

lemma Closed.ring (h : Closed f R w) (U : Uniform G t f R π)
    (s : w.1.length=n) (x : F) (red : cyclic w = true) :
    let p := fun i : Fin n => trace f π w.1 x i.val
    (∀ i, G.Adj (p i) (p (i+1))) ∧ ∀ i, p i ≠ p (i+2) := by
  have pos : 0 < w.1.length := by rw [s];exact NeZero.pos _
  have hp := U.walk (stretch w) x red
  rw [stretch_length pos,s] at hp
  have reduced (k : ℕ) (hk : k < n+2) :
      trace f π (stretch w) x k = trace f π w.1 x (k%n) := by
    by_cases lt : k<n
    · rw [Nat.mod_eq_of_lt lt,stretch_left x _ (by omega)]
    rcases (show k=n ∨ k=n+1 by omega) with t|t
    · rw [t,Nat.mod_self,← s,stretch_left x _ le_rfl,h.finish U]
    · rw [t,← s,h.wrap U _ pos,Nat.add_mod_left]
      by_cases g : 1<w.1.length
      · rw [Nat.mod_eq_of_lt g]
      rw [show 1 = w.1.length by omega,Nat.mod_self,h.finish U]
  constructor
  · intro i
    have r := hp.step i.val (by omega)
    rw [reduced _ (by omega),reduced _ (by omega),Nat.mod_eq_of_lt i.isLt] at r
    dsimp
    rw [Fin.val_add,show (1 : Fin n).val = 1%n by rfl,Nat.add_mod_mod]
    exact r
  · intro i
    have r := hp.nb i.val (by omega)
    rw [reduced _ (by omega),reduced _ (by omega),Nat.mod_eq_of_lt i.isLt] at r
    dsimp
    rw [Fin.val_add,show (2 : Fin n).val = 2%n by rfl,Nat.add_mod_mod]
    exact r

end TwentyTwo.Framed
