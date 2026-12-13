import G22Tiling
import ZigBase
/-!
# Crossing a matching edge with an inverse pair of labels

Look at the labels immediately before and after an occurrence of the
self-inverse label. If equal, reversing the cycle changes both sides.
Otherwise an opposite transition must occur around the cyclic word.
Transport this occurrence back to the original edge.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Labels
variable {V : Type} {G : SimpleGraph V} {f : Letter → V → V} {a : Ring V} {l : Line}

lemma Face.prevAt (A : Face G true f a l) (i : Index) :
    a (i-1) = f (back true (l (i-1))) (a i) := by
  have e := A.U.inv (l (i-1)) (a (i-1))
  rwa [A.step,sub_add_cancel,eq_comm] at e

lemma Face.opposite (A : Face G true f a l)
    (alt : Zig.Alternates G (f 0)) (e : a 1=f 0 (a 0)) :
    ∃ b : Ring V, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ a 21 ≠ b 21 ∧ a 2 ≠ b 2 := by
  have mov (i : Index) : a (i+1)=f 0 (a i) ↔ l i=0 := by
    rw [← A.step]
    exact (A.U.inj _).eq_iff
  have e0 : l 0=0 := (mov 0).mp e
  have al (i : Index) : l i=0 ↔ l (i+1)≠0 := by
    rw [Ne,← mov,← mov,show i+1+1=i+2 from (by decide : ∀ i : Index, i+1+1=i+2) i]
    exact alt a A.good i
  have e1 : l 1≠0 := (al 0).mp e0
  have p : a 21 = f (back true (l 21)) (a 0) := A.prevAt 0
  have r : a 2 = f (l 1) (a 1) := (A.step 1).symm
  by_cases s : l 21=l 1
  · obtain ⟨g,h,comm⟩ := A.U.trans (a 1) (a 0)
    have h' : g (a 0)=a 1 := by
      calc
        _ = g (f 0 (a 1)) := congrArg g (by rw [e];exact (A.U.inv 0 _).symm)
        _ = _ := by rw [comm,h,e]
    have dis : back true (l 21) ≠ l 1 := by
      rw [s]
      exact (by decide : ∀ k, k ≠ 0 → back true k ≠ k) _ e1
    refine ⟨g ∘ rev a,A.good.rev.map g,h,h',?_,?_⟩
    · change a 21 ≠ g (a 2)
      rw [p,r,comm,h]
      exact (A.U.inj _).ne dis
    · change a 2 ≠ g (a 21)
      rw [r,p,comm,h']
      exact (A.U.inj _).ne dis.symm
  have turn : ∃ i : Index, l (i-1) ≠ l 21 ∧ l i=0 ∧ l (i+1) ≠ l 1 := by
    by_contra! bad
    have propagate (n : ℕ) : l (↑(2*n+1 : ℕ))=l 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        let i : Index := ↑(2*n+1 : ℕ) + 1
        have eq : l (i-1)=l 1 := by simpa [i] using ih
        have nz : l (i-1) ≠ 0 := eq ▸ e1
        have z : l i=0 := by
          have v := _root_.mt (al (i-1)).mpr nz
          rwa [sub_add_cancel,not_not] at v
        have b := bad i (by rw [eq];exact Ne.symm s) z
        rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Nat.cast_succ,Nat.cast_succ]
        exact b
    exact s (propagate 10)
  obtain ⟨i,u,z,v⟩ := turn
  obtain ⟨g,h,comm⟩ := A.U.trans (a i) (a 0)
  have h' : g (a (i+1))=a 1 := by rw [(mov i).mpr z,comm,h,e]
  refine ⟨g ∘ atIndex a i,(A.good.atIndex i).map g,by simp [atIndex,h],
    by simpa [atIndex,add_comm] using h',?_,?_⟩
  · change a 21 ≠ g (a (21+i))
    rw [show 21+i=i-1 from (by decide : ∀ i : Index, 21+i=i-1) i,p,A.prevAt,comm,h]
    apply (A.U.inj _).ne
    exact (by decide : ∀ k j, k ≠ j → back true k ≠ back true j) _ _ u.symm
  · change a 2 ≠ g (a (2+i))
    rw [show 2+i=i+1+1 from (by decide : ∀ i : Index, 2+i=i+1+1) i,r,← A.step (i+1),comm,h']
    exact (A.U.inj _).ne v.symm

lemma Uniform.cross [Fintype V] [DecidableRel G.Adj] (U : Uniform G true f)
    (hd : ∀ x, G.degree x=3) (alt : Zig.Alternates G (f 0)) : Zig.Crosses G (f 0) := by
  intro b g e
  obtain ⟨m,B⟩ := U.face hd g
  exact B.opposite alt e
end TwentyTwo.Labels
