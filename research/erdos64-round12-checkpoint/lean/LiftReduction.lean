import LiftProof
import LiftCheck
import LiftTiling
import LiftDescribe

/-!
# Coupled matching reduction at girth twenty

A cycle disjoint from the matching gives a partition. Otherwise take a
frame at the first vertex of a matching edge. Transport along the cycle
and use the complete short-product tests to find a certified word.
-/
namespace Twenty.Framed
open SimpleGraph Function Ports
open Fin.NatCast
open Twenty.Labels (Letter Tiling)
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem coupled_cases (S : Action G M) (C : Coupled G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (a : (cycleGraph 20).Copy G) :
    Tiling G ∨ ∃ (t : Bool) (f : Letter → Frame G M → Frame G M),
      Uniform G t f (Frame.rev S) Frame.root ∧
      (∀ e, ¬ Closed f (Frame.rev S) (List.replicate 20 1,e)) ∧
      ∃ w ∈ survivors t, Closed f (Frame.rev S) w := by
  have ga := goodCopy a
  by_cases hn : Away M a
  · exact .inl (hn.tiling S ga)
  unfold Away at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let c := atIndex a i
  have hc : Good G c := ga.atIndex i
  have e : c 1=M (c 0) := by simp only [c,atIndex,zero_add,add_comm 1 i,hi]
  obtain ⟨x,hx⟩ := Frame.onto S (c 0)
  obtain ⟨t,f,U,ma⟩ := Frame.make S C (c 0)
  by_cases rep : ∃ e, Closed f (Frame.rev S) (List.replicate 20 1,e)
  · obtain ⟨e,h⟩ := rep
    exact .inl (U.repeat_tiling S x ma h)
  have h1 : (f 0 x).root = c 1 := by rw [ma,hx,e]
  obtain ⟨w,A,r⟩ := U.first S.hd S.hg hc x hx h1
  exact .inr ⟨t,f,U,not_exists.mp rep,Trim.reduce U x S.hg h32 A r (Trim.check_all t)⟩

theorem coupled_reduction (S : Action G M) (C : Coupled G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (a : (cycleGraph 20).Copy G)
    (h : ∀ (F : Type) t (f : Letter → F → F) R π (_x : F), Uniform G t f R π →
      (∀ e, ¬ Closed f R (List.replicate 20 1,e)) →
      ∀ w ∈ survivors t, Closed f R w → False) :
    Tiling G := by
  rcases coupled_cases S C h32 a with z|⟨t,f,U,noRep,w,mem,cl⟩
  · exact z
  obtain ⟨x,_⟩ := Frame.onto S (a 0)
  exact (h _ _ _ _ _ x U noRep w mem cl).elim

end Twenty.Framed
#print axioms Twenty.Framed.coupled_reduction
#print axioms Twenty.Framed.Uniform.repeat_tiling
