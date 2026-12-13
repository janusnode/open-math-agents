import LiftFace

/-!
# Lifting an arbitrary shortest cycle from a prescribed first frame
-/
namespace TwentyTwo.Framed
open SimpleGraph Function
open Fin.NatCast
open TwentyTwo.Labels (Letter Word follow follow_append seq seq_succ)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {c : Ring V}
variable [Fintype V] [DecidableRel G.Adj]

lemma Uniform.find (U : Uniform G t f R π) (hd : ∀ y, G.degree y=3)
    {x : F} {y : V} (h : G.Adj (π x) y) : ∃ i, π (f i x)=y := by
  rcases three hd (U.adj _ 0) (U.adj _ 1) (U.adj _ 2) h
      ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide))
    with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  exact ⟨2,e.symm⟩

lemma Uniform.describe (U : Uniform G t f R π) (hd : ∀ y, G.degree y=3)
    (gc : Good G c) (x : F) (hx : π x=c 0) (n : ℕ) :
    ∃ u : Word, u.length=n ∧ ∀ i : ℕ, i ≤ n → trace f π u x i = c ↑i := by
  induction n with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro i hi
    rw [show i=0 by omega,Nat.cast_zero]
    exact hx
  | succ n ih =>
    obtain ⟨v,len,h⟩ := ih
    have e : π (follow f v x) = c ↑n := by
      have b := h n le_rfl
      unfold trace seq at b
      rwa [← len,List.take_length,len] at b
    have edge : G.Adj (π (follow f v x)) (c ↑(n+1)) := by
      rw [e,Nat.cast_succ]
      exact gc.step _
    obtain ⟨i,p⟩ := U.find hd edge
    refine ⟨v ++ [i],by simp [len],?_⟩
    intro j hj
    by_cases lt : j≤n
    · rw [trace,seq,List.take_append_of_le_length (by omega)]
      exact h j lt
    rw [show j=n+1 by omega,trace,seq,
      List.take_of_length_le (by simp [len]),follow_append]
    exact p

lemma Uniform.first (U : Uniform G t f R π) (hd : ∀ y, G.degree y=3) (hg : Girth G)
    (gc : Good G c) (x : F) (hx : π x = c 0) (h1 : π (f 0 x) = c 1) :
    ∃ w, Face G f R π w ∧ w.1.take 1 = [0] := by
  obtain ⟨u,len,h⟩ := U.describe hd gc x hx 22
  have closed : π (follow f u x) = π x := by
    have r := h 22 le_rfl
    unfold trace seq at r
    rw [List.take_of_length_le len.le,show ((22 : ℕ) : Fin 22)=0 by decide] at r
    exact r.trans hx.symm
  obtain ⟨e,cl⟩ := U.transport u x closed
  have red : cyclic (u,e) = true := by
    apply cl.simple_cyclic (p:=c) U (by decide : 3 ≤ 22) len 0 x
    · intro j hj
      rw [zero_add]
      exact h j hj
    intro j hj m
    obtain ⟨pos,i,eq⟩ := m
    have z0 : (j : Fin 22) = 0 := add_left_cancel ((gc.inj eq).trans (add_zero i).symm)
    have val := congrArg Fin.val z0
    rw [Fin.val_natCast,Nat.mod_eq_of_lt hj,Fin.val_zero] at val
    omega
  refine ⟨(u,e),U.makeFace hg len cl red,?_⟩
  have ha : 0 < u.length := by omega
  have r := h 1 (by decide)
  rw [trace,seq_succ _ _ _ ha,Nat.cast_one] at r
  have b : u[0] = 0 := U.inj x (r.trans h1.symm)
  change u.take 1 = [0]
  rw [List.take_succ_eq_append_getElem ha,b];rfl

end TwentyTwo.Framed
