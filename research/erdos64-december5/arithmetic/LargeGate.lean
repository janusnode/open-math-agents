import Bounded45

/-!
The arbitrary-return arithmetic gate for the q=1 dodecagonal-factor approach.
Numerical mechanism: Jonas Jakob Gebendorfer, Theorem 1.1 and Sections 4--5,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
No graph existence, ring existence or simple-lift statement is assumed to be proved here.
-/

namespace DodecagonArithmetic

/-- A balanced alternating block of r-1 defects, and one closing defect, has a dyadic
bounded lift for r at least fourteen. All graph-theoretic work is outside this theorem. -/
theorem large_return_gate (r a b c : ℕ) (hr : 14 ≤ r) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * a + 5 * b + c))) :
    ∃ k : ℕ, 5 ≤ k ∧ 2 ^ k ≤ 5 * r + 54 ∧
      ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool,
        2 ^ k = 7 * r - (4 * a + 5 * b + c) +
          2 * (4 * x + 5 * y + (if e then c else 0)) := by
  let D := 4 * a + 5 * b + c
  let L := 7 * r - D + 24
  have ha : 4 ≤ a := by omega
  have hb : 4 ≤ b := by omega
  have hD : D ≤ 7 * r := by dsimp [D]; omega
  have hDlo : 9 * r - 10 ≤ 2 * D := by dsimp [D]; omega
  have hgate : 7 * r + 72 ≤ 3 * D := by omega
  have hLpos : 38 ≤ L := by dsimp [L, D]; omega
  obtain ⟨k, hklo, hkhi⟩ := dyadic_in_doubling_interval L (by omega)
  have hk5 : 5 ≤ k := by
    by_contra h
    have hkp : k ≤ 4 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hkp
    norm_num at hp
    omega
  have hpow4 : ∃ t : ℕ, 2 ^ k = 4 * t := by
    refine ⟨2 ^ (k - 2), ?_⟩
    have he : k = (k - 2) + 2 := by omega
    have hp := congrArg (fun n : ℕ => 2 ^ n) he
    rw [pow_add] at hp
    norm_num at hp
    omega
  obtain ⟨t, ht⟩ := hpow4
  obtain ⟨u, hu⟩ := hpar
  have hbound : 2 ^ k ≤ 5 * r + 54 := by dsimp [L] at *; omega
  have htwov : 2 ^ k = (2 * t) + (2 * t) := by omega
  have hzlo : 12 ≤ 2 * t - u := by dsimp [L] at hklo; omega
  have hzhi : 2 * t - u ≤ D - 12 := by dsimp [L] at hkhi; omega
  obtain ⟨x, hx, y, hy, e, he⟩ := bounded45c_interval a b c (2 * t - u)
    ha hb hc hzlo hzhi
  refine ⟨k, hk5, hbound, x, hx, y, hy, e, ?_⟩
  omega

end DodecagonArithmetic

#print axioms DodecagonArithmetic.large_return_gate
