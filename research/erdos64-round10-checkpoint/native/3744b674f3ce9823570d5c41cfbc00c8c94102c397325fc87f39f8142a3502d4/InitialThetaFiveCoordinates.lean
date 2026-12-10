import InitialThetaFiveGeometry

namespace InitialThetaFiveGeometry
open SimpleGraph Function
open Fin.NatCast

/-- Same checked R6 alignment-step proof, made available to the path union. -/
private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j,hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j := (ThetaSixNoFourth.copy_adj_iff hmin B _ _).mp (by
    rw [←h1,hj]
    exact A.toHom.map_rel' (by
      have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
      exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j = i ∨ j = i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm

/-- Reuses R6's bounded interval-agreement induction. -/
theorem prefix_agreement {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7)
    (h0 : A 0 = B 0) (h1 : A 1 = B 1)
    (hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B) :
    ∀ i : Fin 12, i.val ≤ l.val → A i = B i := by
  have h2 (h : 2 ≤ l.val) : A 2 = B 2 := alignment_step hmin A B 0 h0 h1 (hm 2 h)
  have h3 (h : 3 ≤ l.val) : A 3 = B 3 := alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 h)
  have h4 (h : 4 ≤ l.val) : A 4 = B 4 := alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 h)
  have h5 (h : 5 ≤ l.val) : A 5 = B 5 := alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 h)
  have h6 (h : 6 ≤ l.val) : A 6 = B 6 := alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 h)
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · change 7 ≤ l.val at hi
    have := l.isLt
    omega
  · change 8 ≤ l.val at hi
    have := l.isLt
    omega
  · change 9 ≤ l.val at hi
    have := l.isLt
    omega
  · change 10 ≤ l.val at hi
    have := l.isLt
    omega
  · change 11 ≤ l.val at hi
    have := l.isLt
    omega

def commonLength : Fin 3 → ℕ := ![1,1,3]
def outerLength : Fin 3 → ℕ := ![2,4,2]

theorem overlap_coordinates {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) :
    ∀ k : Fin 12, k.val ≤ commonLength c ∨ 12-outerLength c ≤ k.val →
      T.A k = T.D (1-k) := by
  let Y := DodecagonTheta.reparam T.D 1 true
  have hY0 : T.A 0 = Y 0 := by
    change T.A 0 = T.D (DodecagonTheta.reindex 1 true 0)
    simpa [DodecagonTheta.reindex] using T.d1.symm
  have hY1 : T.A 1 = Y 1 := by
    change T.A 1 = T.D (DodecagonTheta.reindex 1 true 1)
    simpa [DodecagonTheta.reindex] using T.d0.symm
  let lp : Fin 7 := ⟨commonLength c,by fin_cases c <;> decide⟩
  have hPm (k : Fin 12) (hk : k.val ≤ lp.val) : T.A k ∈ Set.range Y := by
    rw [show Set.range Y = Set.range T.D from DodecagonTheta.range_reparam _ _ _]
    exact (hpat.2 k).mpr (Or.inl hk)
  have hp := prefix_agreement hmin T.A Y lp hY0 hY1 hPm
  let Q := DodecagonTheta.reparam T.A 1 true
  have hQ0 : Q 0 = T.D 0 := by
    change T.A (DodecagonTheta.reindex 1 true 0) = T.D 0
    simpa [DodecagonTheta.reindex] using T.d0.symm
  have hQ1 : Q 1 = T.D 1 := by
    change T.A (DodecagonTheta.reindex 1 true 1) = T.D 1
    simpa [DodecagonTheta.reindex] using T.d1.symm
  let lq : Fin 7 := ⟨outerLength c+1,by fin_cases c <;> decide⟩
  have hQm (k : Fin 12) (hk : k.val ≤ lq.val) : Q k ∈ Set.range T.D := by
    change T.A (1-k) ∈ Set.range T.D
    apply (hpat.2 (1-k)).mpr
    have hf : ∀ c : Fin 3, ∀ k : Fin 12, k.val ≤ outerLength c+1 →
        (1-k).val ≤ commonLength c ∨ 12-outerLength c ≤ (1-k).val := by decide
    exact hf c k hk
  have hq := prefix_agreement hmin Q T.D lq hQ0 hQ1 hQm
  intro k hk
  rcases hk with hk | hk
  · have hh := hp k hk
    exact hh
  · have hf : ∀ c : Fin 3, ∀ k : Fin 12, 12-outerLength c ≤ k.val →
        (1-k).val ≤ outerLength c+1 := by decide
    have hh := hq (1-k) (hf c k hk)
    have hinv : ∀ k : Fin 12, 1-(1-k) = k := by decide
    change T.A (1-(1-k)) = T.D (1-k) at hh
    rwa [hinv] at hh

theorem overlap_A_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (a d : Fin 12) :
    T.A a = T.D d ↔
      (a.val ≤ commonLength c ∨ 12-outerLength c ≤ a.val) ∧ d = 1-a := by
  constructor
  · intro he
    have hp := (hpat.2 a).mp ⟨d,he.symm⟩
    exact ⟨hp,(T.D.injective ((overlap_coordinates hmin T c hpat a hp).symm.trans he)).symm⟩
  · rintro ⟨hp,rfl⟩
    exact overlap_coordinates hmin T c hpat a hp

theorem overlap_B_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (b d : Fin 12) :
    T.B b = T.D d ↔ b.val ≤ commonLength c ∧ d = 1-b := by
  have hle : commonLength c ≤ 5 := by fin_cases c <;> decide
  constructor
  · intro he
    have hb := (hpat.1 b).mp ⟨d,he.symm⟩
    have hh : T.A b = T.D d := (T.clean_eq b (hb.trans hle)).trans he
    exact ⟨hb,((overlap_A_iff hmin T c hpat b d).mp hh).2⟩
  · rintro ⟨hb,rfl⟩
    exact (T.clean_eq b (hb.trans hle)).symm.trans (overlap_coordinates hmin T c hpat b (Or.inl hb))

theorem overlap_AB_iff {V : Type*} {G : SimpleGraph V}
    (T : OrientedThird G) (a b : Fin 12) :
    T.A a = T.B b ↔ a = b ∧ a.val ≤ 5 := by
  constructor
  · intro he
    have ha := (T.clean_mem a).mp ⟨b,he.symm⟩
    exact ⟨T.B.injective ((T.clean_eq a ha).symm.trans he),ha⟩
  · rintro ⟨rfl,ha⟩
    exact T.clean_eq _ ha

#print axioms overlap_coordinates
#print axioms overlap_A_iff
#print axioms overlap_B_iff
end InitialThetaFiveGeometry
