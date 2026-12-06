import Mathlib

/-! Bounds on decagons through short paths in cubic graphs of girth at least ten.
The no-maximal-shared-two-edge-path premise is the exact structural premise of
RocketGorilla's PR174580, rather than uniqueness of a decagon support.
The short-path argument uses Mathlib's cycle extraction theorem directly. -/

namespace DecagonCount

open SimpleGraph Finset Function
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Decagon (G : SimpleGraph V) := (cycleGraph 10).Copy G

def NoShortCycles (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬ cycleGraph n ⊑ G

def NoMaximalTwo (G : SimpleGraph V) : Prop :=
  ∀ c d : Decagon G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 →
    c 3 = d 3 ∨ c 9 = d 9

/-- Pairwise agreement in one of two coordinates forces one coordinate to be constant. -/
theorem pair_star {I A B : Type*} (left : I → A) (right : I → B)
    (meet : ∀ i j, left i = left j ∨ right i = right j) :
    (∀ i j, left i = left j) ∨ (∀ i j, right i = right j) := by
  classical
  by_cases allLeft : ∀ i j, left i = left j
  · exact Or.inl allLeft
  · push Not at allLeft
    obtain ⟨i, j, different⟩ := allLeft
    have same : right i = right j := (meet i j).resolve_left different
    have allRight (t : I) : right t = right i := by
      rcases meet t i with h | h
      · have ne : left t ≠ left j := fun e => different (h.symm.trans e)
        exact ((meet t j).resolve_left ne).trans same.symm
      · exact h
    exact Or.inr fun a b => (allRight a).trans (allRight b).symm

theorem short_paths_eq (short : NoShortCycles G) {u v : V}
    (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (length : p.length + q.length ≤ 8) : p = q := by
  by_contra ne
  obtain ⟨w, _, _, c, hc, bound⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact short c.length hc.three_le_length (by omega)
    ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)

theorem noShortCycles_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) : NoShortCycles G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight

private theorem step (c : Decagon G) (i : Fin 10) : G.Adj (c i) (c (i + 1)) := by
  apply c.toHom.map_rel'
  have h : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 1) := by decide
  exact h i

private def lastFour (c : Decagon G) : G.Walk (c 6) (c 0) :=
  .cons (step c 6) (.cons (step c 7) (.cons (step c 8) (.cons (step c 9) .nil)))

private theorem lastFour_path (c : Decagon G) : (lastFour c).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have h : ([6, 7, 8, 9, 0] : List (Fin 10)).Nodup := by decide
  simpa [lastFour] using h.map c.injective

theorem copy_eq_of_prefix_six (short : NoShortCycles G) (c d : Decagon G)
    (same : ∀ i : Fin 7, c ⟨i.val, by omega⟩ = d ⟨i.val, by omega⟩) : c = d := by
  have h0 : c 0 = d 0 := same 0
  have h6 : c 6 = d 6 := same 6
  have eq := short_paths_eq short (lastFour c) ((lastFour d).copy h6.symm h0.symm)
    (lastFour_path c) ((SimpleGraph.Walk.isPath_copy _ _ _).mpr (lastFour_path d))
    (by simp [lastFour])
  have h7 : c 7 = d 7 := by
    simpa [lastFour, SimpleGraph.Walk.getVert_cons_succ] using
      congrArg (fun p : G.Walk (c 6) (c 0) => p.getVert 1) eq
  have h8 : c 8 = d 8 := by
    simpa [lastFour, SimpleGraph.Walk.getVert_cons_succ] using
      congrArg (fun p : G.Walk (c 6) (c 0) => p.getVert 2) eq
  have h9 : c 9 = d 9 := by
    simpa [lastFour, SimpleGraph.Walk.getVert_cons_succ] using
      congrArg (fun p : G.Walk (c 6) (c 0) => p.getVert 3) eq
  apply SimpleGraph.Copy.ext
  intro i
  fin_cases i
  · exact same 0
  · exact same 1
  · exact same 2
  · exact same 3
  · exact same 4
  · exact same 5
  · exact same 6
  · exact h7
  · exact h8
  · exact h9

section Finite

variable [Fintype V] [DecidableRel G.Adj]

abbrev Next (u v : V) := {w : V // w ∈ (G.neighborFinset v).erase u}

theorem next_card (degree : ∀ v, G.degree v = 3) {u v : V} (uv : G.Adj u v) :
    Fintype.card (Next (G := G) u v) = 2 := by
  have card : ((G.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, degree]
  exact (Fintype.card_of_subtype ((G.neighborFinset v).erase u) (fun _ => Iff.rfl)).trans card

abbrev ThreeSteps (u v : V) :=
  Σ a : Next (G := G) u v, Σ b : Next (G := G) v a.val, Next (G := G) a.val b.val

theorem threeSteps_card (degree : ∀ v, G.degree v = 3) {u v : V} (uv : G.Adj u v) :
    Fintype.card (ThreeSteps (G := G) u v) = 8 := by
  have hadj {u v : V} (a : Next (G := G) u v) : G.Adj v a.val :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp a.property).2
  have inner (a : Next (G := G) u v) :
      Fintype.card (Σ b : Next (G := G) v a.val, Next (G := G) a.val b.val) = 4 := by
    rw [Fintype.card_sigma]
    simp_rw [next_card degree (hadj _)]
    rw [Finset.sum_const, Finset.card_univ, next_card degree (hadj a)]
    rfl
  rw [Fintype.card_sigma]
  simp_rw [inner]
  rw [Finset.sum_const, Finset.card_univ, next_card degree uv]
  rfl

abbrev Prefix3 (a b c d : V) :=
  {C : Decagon G // C 0 = a ∧ C 1 = b ∧ C 2 = c ∧ C 3 = d}

noncomputable def prefix3Code {a b c d : V} (C : Prefix3 (G := G) a b c d) :
    ThreeSteps (G := G) c d := by
  refine ⟨⟨C.val 4, ?_⟩, ⟨C.val 5, ?_⟩, ⟨C.val 6, ?_⟩⟩
  · apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset _ _).mpr ?_⟩
    · exact fun h => (by decide : (4 : Fin 10) ≠ 2)
        (C.val.injective (h.trans C.property.2.2.1.symm))
    · exact (congrArg (fun z => G.Adj z (C.val 4)) C.property.2.2.2).mp (step C.val 3)
  · apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset _ _).mpr (step C.val 4)⟩
    exact fun h => (by decide : (5 : Fin 10) ≠ 3)
      (C.val.injective (h.trans C.property.2.2.2.symm))
  · apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset _ _).mpr (step C.val 5)⟩
    exact fun h => (by decide : (6 : Fin 10) ≠ 4) (C.val.injective h)

theorem prefix3Code_injective (short : NoShortCycles G) {a b c d : V} :
    Injective (prefix3Code (G := G) (a := a) (b := b) (c := c) (d := d)) := by
  intro C D eq
  have h4 := congrArg (fun t : ThreeSteps (G := G) c d => t.1.val) eq
  have h5 := congrArg (fun t : ThreeSteps (G := G) c d => t.2.1.val) eq
  have h6 := congrArg (fun t : ThreeSteps (G := G) c d => t.2.2.val) eq
  apply Subtype.ext
  apply copy_eq_of_prefix_six short
  intro i
  fin_cases i
  · exact C.property.1.trans D.property.1.symm
  · exact C.property.2.1.trans D.property.2.1.symm
  · exact C.property.2.2.1.trans D.property.2.2.1.symm
  · exact C.property.2.2.2.trans D.property.2.2.2.symm
  · exact h4
  · exact h5
  · exact h6

theorem prefix3_card_le_eight (degree : ∀ v, G.degree v = 3) (short : NoShortCycles G)
    (a b c d : V) : Fintype.card (Prefix3 (G := G) a b c d) ≤ 8 := by
  by_cases cd : G.Adj c d
  · have bound := Fintype.card_le_of_injective _
      (prefix3Code_injective short (a := a) (b := b) (c := c) (d := d))
    rwa [threeSteps_card degree cd] at bound
  · have : IsEmpty (Prefix3 (G := G) a b c d) := ⟨fun C => cd (by
      exact (congrArg₂ G.Adj C.property.2.2.1 C.property.2.2.2).mp (step C.val 2))⟩
    simp

abbrev Prefix2 (a b c : V) :=
  {C : Decagon G // C 0 = a ∧ C 1 = b ∧ C 2 = c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem prefix2_star (maximal : NoMaximalTwo G) (a b c : V) :
    (∀ C D : Prefix2 (G := G) a b c, C.val 3 = D.val 3) ∨
      (∀ C D : Prefix2 (G := G) a b c, C.val 9 = D.val 9) := by
  apply pair_star
  intro C D
  exact maximal C.val D.val (C.property.1.trans D.property.1.symm)
    (C.property.2.1.trans D.property.2.1.symm) (C.property.2.2.trans D.property.2.2.symm)

def reverseTwo (c : Decagon G) : Decagon G where
  toHom := ⟨fun i => c (2 - i), fun {i j} h => c.toHom.map_rel' (by
    have finite : ∀ i j : Fin 10, (cycleGraph 10).Adj i j →
        (cycleGraph 10).Adj (2 - i) (2 - j) := by decide
    exact finite i j h)⟩
  injective' := fun _ _ h => sub_right_inj.mp (c.injective h)

omit [Fintype V] [DecidableRel G.Adj] in
theorem reverseTwo_injective : Injective (reverseTwo (G := G)) := by
  intro c d same
  apply SimpleGraph.Copy.ext
  intro i
  have eq := congrArg (fun C : Decagon G => C (2 - i)) same
  have finite : ∀ i : Fin 10, 2 - (2 - i) = i := by decide
  change c (2 - (2 - i)) = d (2 - (2 - i)) at eq
  simpa only [finite] using eq

theorem prefix2_card_le_eight (degree : ∀ v, G.degree v = 3) (short : NoShortCycles G)
    (maximal : NoMaximalTwo G) (a b c : V) :
    Fintype.card (Prefix2 (G := G) a b c) ≤ 8 := by
  rcases isEmpty_or_nonempty (Prefix2 (G := G) a b c) with empty | live
  · rw [Fintype.card_eq_zero_iff.mpr empty]
    exact Nat.zero_le 8
  · let C : Prefix2 (G := G) a b c := Classical.choice live
    rcases prefix2_star maximal a b c with next | previous
    · let f : Prefix2 (G := G) a b c → Prefix3 (G := G) a b c (C.val 3) :=
        fun D => ⟨D.val, D.property.1, D.property.2.1, D.property.2.2, next D C⟩
      have injective : Injective f := by
        intro D E eq
        exact Subtype.ext (congrArg (fun T : Prefix3 (G := G) a b c (C.val 3) => T.val) eq)
      exact (Fintype.card_le_of_injective f injective).trans
        (prefix3_card_le_eight degree short a b c (C.val 3))
    · let f : Prefix2 (G := G) a b c → Prefix3 (G := G) c b a (C.val 9) := fun D =>
        ⟨reverseTwo D.val, by change D.val 2 = c; exact D.property.2.2,
          by change D.val 1 = b; exact D.property.2.1,
          by change D.val 0 = a; exact D.property.1,
          by change D.val 9 = C.val 9; exact previous D C⟩
      have injective : Injective f := by
        intro D E eq
        exact Subtype.ext (reverseTwo_injective
          (congrArg (fun T : Prefix3 (G := G) c b a (C.val 9) => T.val) eq))
      exact (Fintype.card_le_of_injective f injective).trans
        (prefix3_card_le_eight degree short c b a (C.val 9))

abbrev Prefix1 (a b : V) := {C : Decagon G // C 0 = a ∧ C 1 = b}

noncomputable def prefix1Code {a b : V} (C : Prefix1 (G := G) a b) :
    Σ w : Next (G := G) a b, Prefix2 (G := G) a b w.val := by
  have member : C.val 2 ∈ (G.neighborFinset b).erase a := by
    apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset _ _).mpr ?_⟩
    · exact fun h => (by decide : (2 : Fin 10) ≠ 0)
        (C.val.injective (h.trans C.property.1.symm))
    · exact (congrArg (fun z => G.Adj z (C.val 2)) C.property.2).mp (step C.val 1)
  exact ⟨⟨C.val 2, member⟩, ⟨C.val, C.property.1, C.property.2, rfl⟩⟩

theorem prefix1Code_injective {a b : V} :
    Injective (prefix1Code (G := G) (a := a) (b := b)) := by
  intro C D same
  exact Subtype.ext (congrArg (fun t : Σ w : Next (G := G) a b,
    Prefix2 (G := G) a b w.val => t.2.val) same)

theorem prefix1_card_le_sixteen (degree : ∀ v, G.degree v = 3) (short : NoShortCycles G)
    (maximal : NoMaximalTwo G) (a b : V) :
    Fintype.card (Prefix1 (G := G) a b) ≤ 16 := by
  by_cases ab : G.Adj a b
  · calc
      Fintype.card (Prefix1 (G := G) a b) ≤
          Fintype.card (Σ w : Next (G := G) a b, Prefix2 (G := G) a b w.val) :=
        Fintype.card_le_of_injective _ prefix1Code_injective
      _ = ∑ w : Next (G := G) a b, Fintype.card (Prefix2 (G := G) a b w.val) :=
        Fintype.card_sigma
      _ ≤ ∑ _w : Next (G := G) a b, 8 :=
        Finset.sum_le_sum fun w _ => prefix2_card_le_eight degree short maximal a b w.val
      _ = 16 := by
        rw [Finset.sum_const, Finset.card_univ, next_card degree ab]
        rfl
  · have : IsEmpty (Prefix1 (G := G) a b) := ⟨fun C => ab (by
      exact (congrArg₂ G.Adj C.property.1 C.property.2).mp (step C.val 0))⟩
    simp

noncomputable def pathSupports (a b c : V) : Finset (Finset V) :=
  Finset.univ.image fun C : Prefix2 (G := G) a b c => Finset.univ.image C.val

theorem pathSupports_card_le_eight (degree : ∀ v, G.degree v = 3)
    (short : NoShortCycles G) (maximal : NoMaximalTwo G) (a b c : V) :
    (pathSupports (G := G) a b c).card ≤ 8 := by
  exact (Finset.card_image_le).trans (by
    simpa only [Finset.card_univ] using prefix2_card_le_eight degree short maximal a b c)

noncomputable def edgeSupports (a b : V) : Finset (Finset V) :=
  Finset.univ.image fun C : Prefix1 (G := G) a b => Finset.univ.image C.val

theorem edgeSupports_card_le_sixteen (degree : ∀ v, G.degree v = 3)
    (short : NoShortCycles G) (maximal : NoMaximalTwo G) (a b : V) :
    (edgeSupports (G := G) a b).card ≤ 16 := by
  exact (Finset.card_image_le).trans (by
    simpa only [Finset.card_univ] using prefix1_card_le_sixteen degree short maximal a b)

theorem mem_pathSupports (a b c : V) (S : Finset V) :
    S ∈ pathSupports (G := G) a b c ↔
      ∃ C : Decagon G, C 0 = a ∧ C 1 = b ∧ C 2 = c ∧ S = Finset.univ.image C := by
  constructor
  · intro member
    obtain ⟨C, _, eq⟩ := Finset.mem_image.mp member
    exact ⟨C.val, C.property.1, C.property.2.1, C.property.2.2, eq.symm⟩
  · rintro ⟨C, ha, hb, hc, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨C, ha, hb, hc⟩, Finset.mem_univ _, rfl⟩

theorem mem_edgeSupports (a b : V) (S : Finset V) :
    S ∈ edgeSupports (G := G) a b ↔
      ∃ C : Decagon G, C 0 = a ∧ C 1 = b ∧ S = Finset.univ.image C := by
  constructor
  · intro member
    obtain ⟨C, _, eq⟩ := Finset.mem_image.mp member
    exact ⟨C.val, C.property.1, C.property.2, eq.symm⟩
  · rintro ⟨C, ha, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨C, ha, hb⟩, Finset.mem_univ _, rfl⟩

end Finite

end DecagonCount
