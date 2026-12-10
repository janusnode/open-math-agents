import Mathlib

/-!
Finite families of genuinely distinct C12 vertex supports.  The range
reflection below reuses the checked Janus round6/round8 copy-composition
argument.  Counts are supports, never cycle orientations or parametrizations.
-/
namespace DistinctSupportIncidence
open SimpleGraph Function
open Fin.NatCast

/-- Reused copy-composition range reflection (round8 CoverageBridge). -/
theorem mem_comp_range_iff {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (A : (cycleGraph 12).Copy H) (u : U) :
    f u ∈ Set.range (f.comp A) ↔ u ∈ Set.range A := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,f.injective hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,congrArg f hj⟩

theorem ranges_comp_eq_iff {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (A B : (cycleGraph 12).Copy H) :
    Set.range (f.comp A) = Set.range (f.comp B) ↔ Set.range A = Set.range B := by
  constructor
  · intro he
    ext u
    rw [←mem_comp_range_iff f A u,←mem_comp_range_iff f B u,he]
  · intro he
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      have hi : A i ∈ Set.range B := he ▸ (show A i ∈ Set.range A from ⟨i,rfl⟩)
      exact (mem_comp_range_iff f B (A i)).mpr hi
    · rintro ⟨i,rfl⟩
      have hi : B i ∈ Set.range A := he ▸ (show B i ∈ Set.range B from ⟨i,rfl⟩)
      exact (mem_comp_range_iff f A (B i)).mpr hi

/-- `k` distinct vertex supports through `v`, with actual cycle copies. -/
structure SupportFamily {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) where
  cycles : Fin k → (cycleGraph 12).Copy G
  through : ∀ i, v ∈ Set.range (cycles i)
  support_injective : Injective (fun i => Set.range (cycles i))

/-- Faithful embeddings preserve distinct vertex supports. -/
def SupportFamily.map {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {x : U} {k : ℕ} (S : SupportFamily H x k) (f : H.Copy G) :
    SupportFamily G (f x) k where
  cycles i := f.comp (S.cycles i)
  through i := (mem_comp_range_iff f (S.cycles i) x).mpr (S.through i)
  support_injective := by
    intro i j he
    exact S.support_injective ((ranges_comp_eq_iff f (S.cycles i) (S.cycles j)).mp he)

theorem SupportFamily.everywhere {V : Type*} {G : SimpleGraph V} {x : V} {k : ℕ}
    (S : SupportFamily G x k)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (y : V) :
    Nonempty (SupportFamily G y k) := by
  obtain ⟨g,hg⟩ := hvt x y
  rw [←hg]
  exact ⟨S.map g.toCopy⟩

/-- A list shorter than the number of distinct supports cannot exhaust them.
The known list may contain duplicates and need not consist of cycles through v. -/
theorem SupportFamily.exists_new {V : Type*} {G : SimpleGraph V} {v : V} {k m : ℕ}
    (S : SupportFamily G v k) (known : Fin m → (cycleGraph 12).Copy G)
    (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) := by
  classical
  by_contra hn
  have covered (i : Fin k) : ∃ j : Fin m, Set.range (S.cycles i) = Set.range (known j) := by
    by_contra hni
    apply hn
    refine ⟨S.cycles i,S.through i,?_⟩
    intro j he
    exact hni ⟨j,he⟩
  choose pick hpick using covered
  have hinj : Injective pick := by
    intro i j he
    apply S.support_injective
    calc
      Set.range (S.cycles i) = Set.range (known (pick i)) := hpick i
      _ = Set.range (known (pick j)) := congrArg (fun t => Set.range (known t)) he
      _ = Set.range (S.cycles j) := (hpick j).symm
  have hcard : k ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick hinj
  omega

theorem SupportFamily.exists_new_anywhere {V : Type*} {G : SimpleGraph V}
    {x : V} {k m : ℕ} (S : SupportFamily G x k)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (v : V)
    (known : Fin m → (cycleGraph 12).Copy G) (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) := by
  obtain ⟨T⟩ := S.everywhere hvt v
  exact T.exists_new known hsmall

/-- A literal finite patch with k incident distinct supports forces a fresh
C12 through any selected ambient vertex with fewer than k recorded supports. -/
theorem SupportFamily.patch_forces_new {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} {x : U} {k m : ℕ}
    (S : SupportFamily H x k) (f : H.Copy G)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (v : V)
    (known : Fin m → (cycleGraph 12).Copy G) (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) :=
  (S.map f).exists_new_anywhere hvt v known hsmall

/-- Package the original three-support premise without changing its meaning. -/
def familyOfTriple {V : Type*} {G : SimpleGraph V} {v : V}
    (A B C : (cycleGraph 12).Copy G)
    (hA : v ∈ Set.range A) (hB : v ∈ Set.range B) (hC : v ∈ Set.range C)
    (hAB : Set.range A ≠ Set.range B) (hAC : Set.range A ≠ Set.range C)
    (hBC : Set.range B ≠ Set.range C) : SupportFamily G v 3 where
  cycles := ![A,B,C]
  through := by intro i; fin_cases i <;> simp_all
  support_injective := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

theorem triple_everywhere {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b)
    (htriple : ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
      v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
      Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C)
    (v : V) : Nonempty (SupportFamily G v 3) := by
  obtain ⟨x,A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := htriple
  exact (familyOfTriple A B C hA hB hC hAB hAC hBC).everywhere hvt v

#print axioms ranges_comp_eq_iff
#print axioms SupportFamily.map
#print axioms SupportFamily.everywhere
#print axioms SupportFamily.exists_new
#print axioms SupportFamily.patch_forces_new
#print axioms familyOfTriple
#print axioms triple_everywhere
end DistinctSupportIncidence
