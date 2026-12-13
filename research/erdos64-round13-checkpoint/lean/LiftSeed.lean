import LiftProof
import LiftDescribe
import LiftTiling
import ZigBase

/-! Choosing a nonalternating shortest cycle. When every such cycle
meets the matching, a nonalternating one has between one and ten
matching edges. The first letter can then be made the matching letter. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Framed
open Ports
open Labels (Word Letter straight seq seq_succ)
variable {V F : Type} {G : SimpleGraph V} {M : V → V} {t : Bool}
  {f : Letter → F → F} {R : F → F} {π : F → V} {c : Ring V}

lemma few (v : Word) (red : straight true v = true) :
    2 * v.count 0 ≤ v.length + 1 := by
  match v with
  | [] => decide
  | [a] =>
    by_cases h : a=0 <;> simp [h]
  | a::b::u =>
    rw [straight,Bool.and_eq_true,decide_eq_true_eq] at red
    have rest : straight true u = true := by
      cases u with
      | nil => rfl
      | cons x u =>
        have h := red.2
        rw [straight,Bool.and_eq_true] at h
        exact h.2
    have ih := few u rest
    by_cases ha : a=0
    · have hb : b≠0 := by
        intro h
        exact red.1 (by rw [h,ha];rfl)
      simp [ha,hb]
      omega
    by_cases hb : b=0 <;> simp [ha,hb] <;> omega
termination_by v.length

lemma few_of_pair (v : Word) (red : straight true v = true)
    (len : v.length=22) (e : v[0]? ≠ some 0) (r : v[1]? ≠ some 0) :
    v.count 0 < 11 := by
  match v with
  | [] | [_] => simp at len
  | a::b::u =>
    have hu : straight true u = true := by
      match u with
      | [] => rfl
      | _::_ =>
        rw [straight,Bool.and_eq_true,straight,Bool.and_eq_true] at red
        exact red.2.2
    have k := few u hu
    have ha : a≠0 := fun eq => e (by simp [eq])
    have hb : b≠0 := fun eq => r (by simp [eq])
    simp [ha,hb]
    simp at len
    omega

variable [Fintype V] [DecidableRel G.Adj]
lemma twoFree (S : Action G M) (h : ¬ Zig.Alternates G M) :
    ∃ c : Ring V, Good G c ∧ c 1 ≠ M (c 0) ∧ c 2 ≠ M (c 1) := by
  by_contra! bad
  apply h
  intro a g i
  constructor
  · intro he e
    rw [he,S.inv] at e
    exact g.inj.ne ((by decide : ∀ j : Fin 22, j+2≠j) i) e
  intro n
  by_contra e
  apply n
  have z := bad _ (g.atIndex i) (by simpa [atIndex,add_comm] using e)
  simpa [atIndex,add_comm] using z

lemma Uniform.sparse (U : Uniform G t f R π) (hd : ∀ y, G.degree y=3) (hg : Girth G)
    (ma : ∀ p, π (f 0 p) = M (π p)) (g : Good G c) (x : F) (hx : π x=c 0)
    (free1 : c 1 ≠ M (c 0)) (free2 : c 2 ≠ M (c 1)) (meeting : ¬ Away M c) :
    ∃ w, Trim.Live G f R π w ∧ w.1.take 1 = [0] := by
  obtain ⟨u,len,h⟩ := U.describe hd g x hx 22
  have closed : π (Labels.follow f u x) = π x := by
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
    have z0 : (j : Fin 22) = 0 := add_left_cancel ((g.inj eq).trans (add_zero i).symm)
    have val := congrArg Fin.val z0
    rw [Fin.val_natCast,Nat.mod_eq_of_lt hj,Fin.val_zero] at val
    omega
  have same (i : ℕ) (hi : i<22) : u[i]?=some 0 ↔ c (↑i+1)=M (c ↑i) := by
    have s : i < u.length := by omega
    rw [List.getElem?_eq_getElem s,Option.some.injEq]
    have r := h (i+1) hi
    rw [trace,seq_succ _ _ _ s,Nat.cast_succ] at r
    rw [← r,← h i hi.le,trace,← ma]
    exact (U.inj _).eq_iff.symm
  have str := U.straight_of_walk (v:=u) (x:=x) (by
    intro i hi
    rw [h _ (by omega), h _ (by omega)]
    apply g.inj.ne
    rw [Nat.cast_add]
    exact (by decide : ∀ j : Fin 22, j≠j+↑(2:ℕ)) _)
  have B : Trim.Live G f R π (u,e) :=
    ⟨U.makeFace hg len cl red, few_of_pair u str len
      (fun t => free1 ((same 0 (by decide)).mp t))
      (fun t => free2 ((same 1 (by decide)).mp t))⟩
  unfold Away at meeting
  push Not at meeting
  obtain ⟨i,m⟩ := meeting
  refine ⟨_,B.turn U i.val i.isLt,?_⟩
  have mm := (same i.val i.isLt).mpr (by simpa using m)
  change (u.drop i.val ++ _).take 1 = _
  rw [List.take_append_of_le_length (by rw [List.length_drop];omega)]
  rw [List.take_succ_eq_append_getElem (show 0 < (u.drop i.val).length by rw [List.length_drop]; omega),
    List.getElem_drop,List.take_zero,List.nil_append]
  rw [List.getElem?_eq_getElem (show i.val<u.length by omega),Option.some.injEq] at mm
  exact congrArg (fun c => [c]) mm

end TwentyTwo.Framed
