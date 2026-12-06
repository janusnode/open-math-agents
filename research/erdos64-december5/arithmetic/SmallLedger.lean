import Bounded45

/-!
Kernel-checked 66-cell arithmetic ledger for small dodecagon-factor returns.
The mechanism and source table are attributed to Jonas Jakob Gebendorfer, Appendix A,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This file independently enumerates the formula instead of importing external results.
-/

namespace DodecagonArithmetic

def CountFour (r : ℕ) (startsFour : Bool) : ℕ :=
  if startsFour then r / 2 else (r - 1) / 2

def SmallLift (r a b c P : ℕ) : Prop :=
  ∃ x : Fin 7, x.val ≤ a ∧ ∃ y : Fin 7, y.val ≤ b ∧ ∃ e : Bool,
    P = 7 * r - (4 * a + 5 * b + c) +
      2 * (4 * x.val + 5 * y.val + (if e then c else 0))

instance (r a b c P : ℕ) : Decidable (SmallLift r a b c P) := by
  unfold SmallLift
  infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- All parity-compatible phase/closing-defect cases for return lengths 3 through 13. -/
theorem small_ledger : ∀ rr : Fin 11, ∀ startsFour : Bool, ∀ cc : Fin 6,
    let r := rr.val + 3
    let a := CountFour r startsFour
    let b := r - 1 - a
    let c := cc.val
    let m := 7 * r - (4 * a + 5 * b + c)
    m % 2 = 0 →
      m < 12 ∨ SmallLift r a b c 12 ∨ SmallLift r a b c 32 ∨ SmallLift r a b c 64 := by
  decide

theorem small_ledger_nat (r c : ℕ) (startsFour : Bool) (hr : 3 ≤ r) (hr' : r ≤ 13)
    (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * CountFour r startsFour +
      5 * (r - 1 - CountFour r startsFour) + c))) :
    7 * r - (4 * CountFour r startsFour + 5 * (r - 1 - CountFour r startsFour) + c) < 12 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 12 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 32 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 64 := by
  have h := small_ledger ⟨r - 3, by omega⟩ startsFour ⟨c, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hr] at h
  exact h (Nat.even_iff.mp hpar)

end DodecagonArithmetic

#print axioms DodecagonArithmetic.small_ledger
#print axioms DodecagonArithmetic.small_ledger_nat
