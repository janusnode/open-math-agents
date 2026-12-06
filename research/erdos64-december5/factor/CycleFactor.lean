import Mathlib

/-! Coordinates for a spanning family of equal-length cycles with unique supports.
This is a structural lemma, not an Erdős 64 conclusion. -/
namespace CycleFactor
open SimpleGraph Function
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) : Finset V :=
  Finset.univ.image C

noncomputable def supports (n : Nat) (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (fun C : (cycleGraph n).Copy G => support C)

abbrev Factor (n : Nat) (G : SimpleGraph V) := {S : Finset V // S ∈ supports n G}

omit [Fintype V] in
lemma mem_support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) (v : V) :
    v ∈ support C ↔ v ∈ Set.range C := by
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]

lemma mem_supports {n : Nat} {G : SimpleGraph V} (S : Finset V) :
    S ∈ supports n G ↔ ∃ C : (cycleGraph n).Copy G, support C = S := by
  simp only [supports, Finset.mem_image, Finset.mem_univ, true_and]

noncomputable def representative {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    (cycleGraph n).Copy G := Classical.choose ((mem_supports F.val).mp F.property)

lemma representative_support {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    support (representative F) = F.val :=
  Classical.choose_spec ((mem_supports F.val).mp F.property)

noncomputable def vertex {n : Nat} {G : SimpleGraph V} (p : Factor n G × Fin n) : V :=
  representative p.1 p.2

/-- Different cycle supports are disjoint whenever supports through a vertex are unique. -/
theorem factor_disjoint {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D)
    (F H : Factor n G) (different : F ≠ H) : Disjoint F.val H.val := by
  apply Finset.disjoint_left.mpr
  intro v hvF hvH
  have same := unique (representative F) (representative H) v
    ((mem_support _ v).mp ((representative_support F).symm ▸ hvF))
    ((mem_support _ v).mp ((representative_support H).symm ▸ hvH))
  have supportsSame : F.val = H.val := by
    rw [← representative_support F, ← representative_support H]
    ext w
    exact (mem_support _ w).trans ((Set.ext_iff.mp same w).trans (mem_support _ w).symm)
  exact different (Subtype.ext supportsSame)

theorem vertex_injective {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Injective (vertex (n := n) (G := G)) := by
  rintro ⟨F, i⟩ ⟨H, j⟩ eq
  change representative F i = representative H j at eq
  have hvF : representative F i ∈ F.val := by
    rw [← representative_support F]; exact (mem_support _ _).mpr ⟨i, rfl⟩
  have hvH : representative H j ∈ H.val := by
    rw [← representative_support H]; exact (mem_support _ _).mpr ⟨j, rfl⟩
  have same : F = H := by
    by_contra diff
    exact Finset.disjoint_left.mp (factor_disjoint unique F H diff) hvF (eq.symm ▸ hvH)
  subst H
  have indices : i = j := (representative F).injective eq
  subst j
  rfl

theorem vertex_surjective {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C) :
    Surjective (vertex (n := n) (G := G)) := by
  intro v
  obtain ⟨C, hv⟩ := cover v
  let F : Factor n G := ⟨support C, (mem_supports _).mpr ⟨C, rfl⟩⟩
  have member : v ∈ support (representative F) := by
    rw [representative_support]; exact (mem_support C v).mpr hv
  obtain ⟨i, hi⟩ := (mem_support _ v).mp member
  exact ⟨(F, i), hi⟩

/-- Explicit product coordinates for the finite cycle factor. -/
noncomputable def coordinates {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    (Factor n G × Fin n) ≃ V :=
  Equiv.ofBijective vertex ⟨vertex_injective unique, vertex_surjective cover⟩

theorem card_eq {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Fintype.card V = n * Fintype.card (Factor n G) := by
  have h := Fintype.card_congr (coordinates cover unique)
  simpa [Fintype.card_prod, mul_comm] using h.symm

end CycleFactor
#print axioms CycleFactor.coordinates
#print axioms CycleFactor.card_eq
