import LargeGate
import SmallLedger

/-!
Complete numerical alternative for alternating dodecagon-factor returns.
Attribution: Jonas Jakob Gebendorfer's first-return argument and numerical ledger,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This theorem has explicit numerical hypotheses only; no graph theorem follows without
the separate first-return and simple-lift constructions.
-/

namespace DodecagonArithmetic

def NumericalLift (r a b c P : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool,
    P = 7 * r - (4 * a + 5 * b + c) +
      2 * (4 * x + 5 * y + (if e then c else 0))

theorem SmallLift.to_numerical {r a b c P : ℕ} (h : SmallLift r a b c P) :
    NumericalLift r a b c P := by
  obtain ⟨x, hx, y, hy, e, he⟩ := h
  exact ⟨x.val, hx, y.val, hy, e, he⟩

theorem balanced_counts_phase (r a b : ℕ) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) :
    ∃ startsFour : Bool, a = CountFour r startsFour ∧ b = r - 1 - a := by
  by_cases h : b ≤ a
  · refine ⟨true, ?_, by omega⟩
    simp only [CountFour, if_true]
    omega
  · refine ⟨false, ?_, by omega⟩
    simp only [CountFour, Bool.false_eq_true, if_false]
    omega

/-- The complete arithmetic alternative. In the intended graph application, the first
two disjuncts contradict girth/uniqueness; the third supplies a dyadic simple-lift length. -/
theorem numerical_gate (r a b c : ℕ) (hr : 3 ≤ r) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * a + 5 * b + c))) :
    7 * r - (4 * a + 5 * b + c) < 12 ∨
      NumericalLift r a b c 12 ∨
      ∃ k : ℕ, 5 ≤ k ∧ 2 ^ k ≤ 5 * r + 54 ∧ NumericalLift r a b c (2 ^ k) := by
  by_cases hlarge : 14 ≤ r
  · obtain ⟨k, hk, hbnd, h⟩ := large_return_gate r a b c hlarge hab hab₁ hab₂ hc hpar
    exact Or.inr (Or.inr ⟨k, hk, hbnd, h⟩)
  · obtain ⟨phase, ha, hb⟩ := balanced_counts_phase r a b hab hab₁ hab₂
    have hs := small_ledger_nat r c phase hr (by omega) hc
    rw [← ha, ← hb] at hs
    rcases hs hpar with hshort | h12 | h32 | h64
    · exact Or.inl hshort
    · exact Or.inr (Or.inl h12.to_numerical)
    · exact Or.inr (Or.inr ⟨5, by decide, by norm_num, h32.to_numerical⟩)
    · exact Or.inr (Or.inr ⟨6, by decide, by norm_num; omega, h64.to_numerical⟩)

end DodecagonArithmetic

#print axioms DodecagonArithmetic.numerical_gate
