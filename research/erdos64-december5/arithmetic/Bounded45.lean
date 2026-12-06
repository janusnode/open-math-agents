import Mathlib

/-!
Pure arithmetic for the q=1 dodecagonal-factor approach to Erdős 64.
The bounded 4/5 interval follows the numerical mechanism of Jonas Jakob Gebendorfer,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This file proves no graph-theoretic or full q=1 statement.
-/

namespace DodecagonArithmetic

def Bounded45 (a b n : ℕ) : Prop := ∃ x ≤ a, ∃ y ≤ b, n = 4 * x + 5 * y

private theorem small_table : ∀ n : Fin 13,
    ∃ x : Fin 5, ∃ y : Fin 5, n.val + 12 = 4 * x.val + 5 * y.val := by decide

theorem bounded45_small {a b n : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hn : 12 ≤ n) (hn' : n ≤ 24) : Bounded45 a b n := by
  obtain ⟨x, y, hxy⟩ := small_table ⟨n - 12, by omega⟩
  refine ⟨x.val, by omega, y.val, by omega, ?_⟩
  change n - 12 + 12 = 4 * x.val + 5 * y.val at hxy
  omega

theorem bounded45_mono {a b a' b' n : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (h : Bounded45 a b n) : Bounded45 a' b' n := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  exact ⟨x, hx.trans ha, y, hy.trans hb, he⟩

theorem bounded45_complement {a b n : ℕ} (hn : n ≤ 4 * a + 5 * b)
    (h : Bounded45 a b (4 * a + 5 * b - n)) : Bounded45 a b n := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  refine ⟨a - x, by omega, b - y, by omega, ?_⟩
  omega

/-- Every integer in the central interval is a bounded sum of fours and fives. -/
theorem bounded45_interval (a b n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hn : 12 ≤ n) (hn' : n ≤ 4 * a + 5 * b - 12) : Bounded45 a b n := by
  have main : ∀ s : ℕ, ∀ a b n : ℕ, a + b = s → 4 ≤ a → 4 ≤ b →
      12 ≤ n → n ≤ 4 * a + 5 * b - 12 → Bounded45 a b n := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b n hs ha hb hn hn'
      by_cases ha4 : a = 4
      · subst a
        by_cases hb4 : b = 4
        · subst b
          exact bounded45_small (by omega) (by omega) hn (by omega)
        · have hb5 : 5 ≤ b := by omega
          by_cases hprev : n ≤ 4 * 4 + 5 * (b - 1) - 12
          · have hp := ih (4 + (b - 1)) (by omega) 4 (b - 1) n rfl
              (by omega) (by omega) hn hprev
            exact bounded45_mono (by omega) (by omega) hp
          · apply bounded45_complement (by omega)
            apply bounded45_small (by omega) hb <;> omega
      · have ha5 : 5 ≤ a := by omega
        by_cases hprev : n ≤ 4 * (a - 1) + 5 * b - 12
        · have hp := ih ((a - 1) + b) (by omega) (a - 1) b n rfl
            (by omega) hb hn hprev
          exact bounded45_mono (by omega) (by omega) hp
        · apply bounded45_complement (by omega)
          apply bounded45_small ha hb <;> omega
  exact main (a + b) a b n rfl ha hb hn hn'

def Bounded45c (a b c n : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool, n = 4 * x + 5 * y + (if e then c else 0)

/-- Adding one optional defect of size at most five fills the translated interval too. -/
theorem bounded45c_interval (a b c n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : c ≤ 5) (hn : 12 ≤ n) (hn' : n ≤ 4 * a + 5 * b + c - 12) :
    Bounded45c a b c n := by
  by_cases hbase : n ≤ 4 * a + 5 * b - 12
  · obtain ⟨x, hx, y, hy, he⟩ := bounded45_interval a b n ha hb hn hbase
    exact ⟨x, hx, y, hy, false, by simpa using he⟩
  · obtain ⟨x, hx, y, hy, he⟩ := bounded45_interval a b (n - c) ha hb
      (by omega) (by omega)
    refine ⟨x, hx, y, hy, true, ?_⟩
    simp only [if_true]
    omega

/-- A power of two lies in every positive half-open doubling interval. -/
theorem dyadic_in_doubling_interval (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
  by_cases hn1 : n = 1
  · subst n
    exact ⟨0, by decide, by decide⟩
  let k := Nat.clog 2 n
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hp : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k, hlo, ?_⟩
  have he : k = (k - 1) + 1 := by omega
  calc
    2 ^ k = 2 ^ (k - 1) * 2 := by rw [he, pow_succ, Nat.add_sub_cancel]
    _ < 2 * n := by omega

end DodecagonArithmetic

#print axioms DodecagonArithmetic.bounded45_interval
#print axioms DodecagonArithmetic.bounded45c_interval
#print axioms DodecagonArithmetic.dyadic_in_doubling_interval
