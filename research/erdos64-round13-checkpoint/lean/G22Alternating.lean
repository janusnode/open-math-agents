import G22Tiling
import ZigBase

/-! A paired-label counterexample whose 22-cycles do not all alternate
admits a nonalternating seed. Renaming and changing its basepoint or
direction will never turn it into an alternating word. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels

def Alternating (l : Line) : Prop := ∀ i, l i = 0 ↔ l (i+1) ≠ 0

lemma Orbit.alternating {l m : Line} (o : Orbit true l m) :
    Alternating m → Alternating l := by
  have perm0 : ∀ r i, perm true r i = 0 ↔ i = 0 := by decide
  have back0 : ∀ i, back true i = 0 ↔ i = 0 := by decide
  induction o with
  | start => exact id
  | @move v _ z r ih =>
    intro hm
    apply ih
    intro i
    by_cases hz : z < 22
    · have e := hm (i-↑z)
      rw [perm0, ne_eq, perm0] at e
      simpa [orient,slot,hz,← add_assoc] using e
    · have e := hm (↑z-(i+1))
      rw [perm0, ne_eq, perm0] at e
      have e' : v (i+1) = 0 ↔ ¬v i = 0 := by
        simp only [orient,slot,if_neg hz,back0,sub_sub_cancel] at e
        rw [show (↑z : Index) - (↑z - (i+1) + 1) = i by abel] at e
        exact e
      tauto

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {f : Letter → V → V}

theorem Uniform.alternative (U : Uniform G true f) (hd : ∀ x, G.degree x = 3) :
    Zig.Alternates G (f 0) ∨ ∃ a l, Face G true f a l ∧ ∀ m, Orbit true l m → ¬Alternating m := by
  by_cases h : ∀ a l, Face G true f a l → Alternating l
  · left
    intro a ha i
    obtain ⟨l,A⟩ := U.face hd ha
    have he (j : Index) : a (j+1) = f 0 (a j) ↔ l j = 0 := by
      rw [← A.step]
      exact (U.inj _).eq_iff
    rw [he i,show i+2=i+1+1 by abel,ne_eq,he (i+1)]
    exact h a l A i
  · push Not at h
    obtain ⟨a,l,A,hn⟩ := h
    exact .inr ⟨a,l,A,fun _ o alt => hn (o.alternating alt)⟩
end TwentyTwo.Labels
