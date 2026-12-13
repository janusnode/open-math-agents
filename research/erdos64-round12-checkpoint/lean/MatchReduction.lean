import MatchCases
/-!
# Nonalternating cycles in the independent action force a 64-cycle

Starting with a three-edge run, the next run has one or three edges.
Both patterns give 64. A four-edge run must be followed by a single
nonmatching edge and then a new four-edge run. Repeating this advance
by seven three times shifts the first matching edge by one, impossible.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

theorem threeRun (h : Has G M 5) : cycleGraph 64 ⊑ G := by
  obtain ⟨a,ga,p⟩ := h
  have m0 := p.first
  have m1 := p.inside 1 (by decide) (by decide)
  have m2 := p.inside 2 (by decide) (by decide)
  have m3 := p.inside 3 (by decide) (by decide)
  have m4 := p.last
  rcases possibilities S H (ga.atIndex 4) m4 with q|q|q
  · exact threeOne S H ga m0 m1 m2 m3 m4 (q.inside 1 (by decide) (by decide)) q.last
  · exact threeThree S H ga m0 m1 m2 m3 m4 (q.inside 1 (by decide) (by decide))
      (q.inside 2 (by decide) (by decide)) (q.inside 3 (by decide) (by decide)) q.last
  · exact (separate S ⟨_,ga,p⟩ ⟨_,ga.atIndex _,q⟩).elim

theorem repeatSeven (no : ¬cycleGraph 64 ⊑ G) (ga : Good G a) (p : Gap M a 6) :
    Gap M (atIndex a 7) 6 := by
  have m0 := p.first
  have m1 := p.inside 1 (by decide) (by decide)
  have m2 := p.inside 2 (by decide) (by decide)
  have m3 := p.inside 3 (by decide) (by decide)
  have m4 := p.inside 4 (by decide) (by decide)
  have m5 := p.last
  rcases possibilities S H (ga.atIndex 5) m5 with q|q|q
  · rcases possibilities S H (ga.atIndex 7) q.last with t|t|t
    · exact (no (fourOneOne S H ga m0 m1 m2 m3 m4 m5
        (q.inside 1 (by decide) (by decide)) q.last (t.inside 1 (by decide) (by decide)) t.last)).elim
    · exact (no (threeRun S H ⟨_,ga.atIndex 7,t⟩)).elim
    · exact t
  · exact (no (threeRun S H ⟨_,ga.atIndex 5,q⟩)).elim
  · exact (no (fourFour S H ga m0 m1 m2 m3 m4 m5
      (q.inside 1 (by decide) (by decide)) (q.inside 2 (by decide) (by decide))
      (q.inside 3 (by decide) (by decide)) (q.inside 4 (by decide) (by decide)) q.last)).elim

theorem fourRun (h : Has G M 6) : cycleGraph 64 ⊑ G := by
  obtain ⟨a,ga,p⟩ := h
  by_contra no
  have q := repeatSeven S H no ga p
  have t := repeatSeven S H no (ga.atIndex 7) q
  have u := repeatSeven S H no ((ga.atIndex 7).atIndex 7) t
  exact next_not S ga p.first u.first

theorem alternating (no : ¬cycleGraph 64 ⊑ G) (a : Ring V) (ga : Good G a) (i : Fin 20) :
    a (i+1)=M (a i) ↔ a (i+2) ≠ M (a (i+1)) := by
  have shift (j : Fin 20) (h : Mark M a j) : Mark M a (j+1+1) := by
    have m : Mark M (atIndex a j) 0 := (rotMark M a j 0).mpr (by simpa)
    rcases possibilities S H (ga.atIndex j) m with p|p|p
    · have q := (rotMark M a j _).mp p.last
      rwa [show j+1+1 = (↑(3:ℕ):Fin 20)-1+j by
        rw [show (↑(3:ℕ):Fin 20)-1=1+1 by decide];abel]
    · exact (no (threeRun S H ⟨_,ga.atIndex _,p⟩)).elim
    · exact (no (fourRun S H ⟨_,ga.atIndex _,p⟩)).elim
  obtain ⟨j,hj⟩ := H a ga
  have go (n : ℕ) : Mark M a (j+↑n) ∨ Mark M a (j+↑n+1) := by
    induction n with
    | zero => exact Or.inl (by simpa using hj)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      rcases ih with h|h
      · exact Or.inr (shift _ h)
      · exact Or.inl h
  have t : Mark M a i ∨ Mark M a (i+1) := by simpa using go (i-j).val
  rw [show i+2=i+1+1 by rw [show (2:Fin 20)=1+1 by decide,add_assoc]]
  exact ⟨next_not S ga,fun h => t.resolve_right h⟩

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.alternating
