import TwentyTwoMatching

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}

structure Petal (G : SimpleGraph V) (A : Ring V) (i : Fin 22) (x : ℕ) (B : Ring V) : Prop where
  a : Good G A
  b : Good G B
  pos : 0 < x
  le : x ≤ 11
  common : ∀ k : ℕ, k ≤ x → B k = A (i+↑k)
  left : B 21 ≠ A (i-1)
  right : B (↑x+1) ≠ A (i+↑x+1)

variable {A B : Ring V} {i : Fin 22} {x : ℕ}

/-- Two girth cycles agreeing along a maximal nonempty path have no further intersection. -/
lemma Petal.only (h : Petal G A i x B) (hg : Girth G) {u v : Fin 22} (he : B u = A v) :
    u.val ≤ x ∧ v = i+u := by
  have hc (t : Fin 22) (ht : t.val ≤ x) : B t = A (i+t) := by
    simpa using h.common t.val ht
  by_cases hu : u.val ≤ x
  · exact ⟨hu, h.a.inj (he.symm.trans (hc u hu))⟩
  let w := v-i
  have hw : ¬ w.val ≤ x := by
    intro hw
    have he' : B u = B w := by rw [hc w hw]; simpa [w] using he
    exact hu ((h.b.inj he').symm ▸ hw)
  have hx := h.pos
  have hl := h.le
  by_cases ht : u.val + w.val < 24
  · have hsub (t : Fin 22) (hgt : x < t.val) : t-(x : Fin 22) ≠ 0 ∧
        (t-(x : Fin 22)).val = t.val - x := by
      have hv : (x : Fin 22).val = x := Nat.mod_eq_of_lt (by omega)
      have hval : (t-(x : Fin 22)).val = t.val - x := by
        rw [Fin.val_sub, hv]
        omega
      exact ⟨by omega, hval⟩
    obtain ⟨hu1, hu2⟩ := hsub u (by omega)
    obtain ⟨hw1, hw2⟩ := hsub w (by omega)
    exfalso
    apply (h.b.atIndex x).apart (h.a.atIndex (i+↑x)) hg
      (by simpa [atIndex] using h.common x le_rfl)
      (by simpa [atIndex, add_comm] using h.right)
      (u-↑x) (w-↑x) hu1 hw1 (by omega)
    simpa [atIndex, w, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using he
  · have hh : ∀ r s : Fin 22, r ≠ 0 → s ≠ 0 → 24 ≤ r.val+s.val →
        -r ≠ 0 ∧ -s ≠ 0 ∧ (-r).val+(-s).val < 22 := by decide
    obtain ⟨h3,h4,h5⟩ := hh u w (by omega) (by omega) (by omega)
    exfalso
    apply h.b.flip.apart (h.a.atIndex i).flip hg
      (by simpa [atIndex, TwentyTwo.flip] using h.common 0 (Nat.zero_le _))
      (by simpa [atIndex, TwentyTwo.flip, sub_eq_neg_add, show (-1 : Fin 22) = 21 by decide] using h.left)
      (-u) (-w) h3 h4 h5
    simpa [atIndex, TwentyTwo.flip, w] using he

end TwentyTwo.Star
