import Tree22
open Fin.NatCast
namespace TwentyTwo.Word
variable {w : W}

lemma Regular.uniform (h : Regular w) (i : Fin 22) (e : w i=w (i+1)) :
    w (i+1)=w (i+2) := by
  let t : W := fun k => decide (w (i+k) ≠ w i)
  have tr (k l : Fin 22) : t k=t l ↔ w (i+k)=w (i+l) := by
    dsimp [t]
    cases w i <;> cases w (i+k) <;> cases w (i+l) <;> decide
  have ht : Regular t := by
    constructor
    · intro j k
      simp only [tr,← add_assoc]
      exact h.mid _ _
    · intro j k
      simp only [tr,← add_assoc]
      exact h.long _ _
  by_contra hn
  exact no001 ht (by simp [t]) (by simp [t,e])
    (by simp [t,show w (i+2)≠w i from fun u => hn (e.symm.trans u.symm)])

theorem Regular.period (h : Regular w) : w 0=w 2 := by
  by_cases e : w 0=w 1
  · exact e.trans (h.uniform 0 e)
  by_cases f : w 1=w 2
  · have a (n : ℕ) : w (1+↑n)=w (1+↑n+1) := by
      induction n with
      | zero => exact f
      | succ n ih =>
        simpa only [Nat.cast_succ,← add_assoc, show (2 : Fin 22)=1+1 by decide]
          using h.uniform (1+↑n) ih
    exact (e (a 21)).elim
  cases p : w 0 <;> cases q : w 1 <;> cases r : w 2 <;> simp_all

end TwentyTwo.Word
#print axioms TwentyTwo.Word.Regular.period
