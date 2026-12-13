import Thread22Check
open SimpleGraph
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
variable (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (no : ¬ Zig.Power G)
include S odd no

lemma Ticket.descent (A : Ticket) (rank : Word → ℕ)
    (ok : A.passed rank) (h : Live G M A.w) :
    ∃ z, Live G M z ∧ rank (canonical z) < rank A.w := by
  simp only [passed,Bool.and_eq_true,bne_iff_ne] at ok
  have H := A.schedule S h ok.1.1 ok.1.2
  obtain ⟨i,m,C,a,b,ha,hb,W⟩ := H.window S odd no
  have hit := A.checked rank ha hb W.member ok.1.1 ok.2
  let mid := Middle (fun j => (A.pick (i+j)).main) m
  have take (d e : Bool) (u : A.down rank m C a b mid d e) :
      ∃ z, Live G M z ∧ rank (canonical z) < rank A.w := by
    simp only [down,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
    exact ⟨_,W.valid d e u.1,by rw [rapid_eq];exact u.2⟩
  simp only [reject,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hit
  rcases hit with ((((⟨alert,anti⟩|miss)|r)|r)|r)|r
  · exact (W.guard alert anti).elim
  · exact (Bool.eq_false_iff.mp miss (by rw [← quick_eq W.shape];exact W.hit)).elim
  · exact take false false r
  · exact take false true r
  · exact take true false r
  · exact take true true r

lemma exclusion (rank : Word → ℕ) (jobs : List Ticket)
    (ok : jobs.all (fun A => A.passed rank))
    (cover : jobs.map Ticket.w = representatives)
    (small : representatives.all (fun w => decide (rank w < rank 1398101)))
    (sound : ∀ w : Word, Live G M w → Live G M (canonical w) ∧
      (canonical w ∈ representatives ∨ canonical w = 1398101))
    (w : Word) (hw : w ∈ representatives) : ¬ Live G M w := by
  induction w using WellFounded.induction (measure rank).wf with
  | h w ih =>
    intro live
    have member : w ∈ jobs.map Ticket.w := cover.symm ▸ hw
    obtain ⟨A,u,rfl⟩ := List.mem_map.mp member
    obtain ⟨z,zlive,less⟩ := A.descent S odd no rank (List.all_eq_true.mp ok _ u) live
    obtain ⟨gen,hz|alt⟩ := sound _ zlive
    · exact ih _ less hz gen
    · have lt : rank A.w < rank 1398101 :=
        of_decide_eq_true (List.all_eq_true.mp small _ hw)
      rw [alt] at less
      omega

end TwentyTwo.Thread
