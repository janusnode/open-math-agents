import DecagonCount

/-! A unique two-edge-path condition makes the number of decagon supports
through a vertex at most three. Vertex transitivity makes the number uniform.
This classifies the count, not the resulting map or quotient structures. -/

namespace DecagonIncidence

open SimpleGraph Finset Function DecagonCount
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def support (C : Decagon G) : Finset V := Finset.univ.image C

noncomputable def decagonSets (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (support (G := G))

noncomputable def supportsAt (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  (decagonSets G).filter fun S => v ∈ S

def UniqueTwo (G : SimpleGraph V) : Prop :=
  ∀ C D : Decagon G, C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → support C = support D

omit [Fintype V] [DecidableRel G.Adj] in
theorem support_eq_iff_range_eq (C D : Decagon G) :
    support C = support D ↔ Set.range C = Set.range D := by
  constructor
  · intro eq
    ext v
    have same : v ∈ support C ↔ v ∈ support D := by rw [eq]
    simpa only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using same
  · intro eq
    ext v
    have same := Set.ext_iff.mp eq v
    simpa only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using same

omit [Fintype V] [DecidableRel G.Adj] in
theorem uniqueTwo_iff_range : UniqueTwo G ↔
    ∀ C D : Decagon G, C 0 = D 0 → C 1 = D 1 → C 2 = D 2 →
      Set.range C = Set.range D := by
  constructor
  · intro unique C D h0 h1 h2
    exact (support_eq_iff_range_eq C D).mp (unique C D h0 h1 h2)
  · intro unique C D h0 h1 h2
    exact (support_eq_iff_range_eq C D).mpr (unique C D h0 h1 h2)

omit [DecidableRel G.Adj] in
theorem mem_decagonSets (S : Finset V) :
    S ∈ decagonSets G ↔ ∃ C : Decagon G, S = support C := by
  simp only [decagonSets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, eq⟩; exact ⟨C, eq.symm⟩
  · rintro ⟨C, eq⟩; exact ⟨C, eq.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem step (C : Decagon G) (i : Fin 10) : G.Adj (C i) (C (i + 1)) := by
  apply C.toHom.map_rel'
  have finite : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 1) := by decide
  exact finite i

def rotate (C : Decagon G) (k : Fin 10) : Decagon G where
  toHom := ⟨fun i => C (i + k), fun {i j} h => C.toHom.map_rel' (by
    have finite : ∀ k i j : Fin 10, (cycleGraph 10).Adj i j →
      (cycleGraph 10).Adj (i + k) (j + k) := by decide
    exact finite k i j h)⟩
  injective' := fun _ _ h => add_right_cancel (C.injective h)

omit [Fintype V] [DecidableRel G.Adj] in
theorem support_rotate (C : Decagon G) (k : Fin 10) : support (rotate C k) = support C := by
  ext v
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, ?_⟩
    change C (i - k + k) = C i
    rw [sub_add_cancel]

omit [Fintype V] [DecidableRel G.Adj] in
theorem support_reverseTwo (C : Decagon G) : support (reverseTwo C) = support C := by
  ext v
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨2 - i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨2 - i, ?_⟩
    change C (2 - (2 - i)) = C i
    have finite : ∀ i : Fin 10, 2 - (2 - i) = i := by decide
    rw [finite]

omit [DecidableRel G.Adj] in
theorem exists_centered {S : Finset V} {v : V} (member : S ∈ supportsAt G v) :
    ∃ C : Decagon G, C 1 = v ∧ support C = S := by
  obtain ⟨setMember, vertexMember⟩ := Finset.mem_filter.mp member
  obtain ⟨C, rfl⟩ := (mem_decagonSets S).mp setMember
  obtain ⟨i, _, eq⟩ := Finset.mem_image.mp vertexMember
  refine ⟨rotate C (i - 1), ?_, support_rotate C (i - 1)⟩
  change C (1 + (i - 1)) = v
  have finite : ∀ i : Fin 10, 1 + (i - 1) = i := by decide
  rw [finite]
  exact eq

noncomputable def centerCopy {v : V} (S : {S : Finset V // S ∈ supportsAt G v}) : Decagon G :=
  (exists_centered S.property).choose

omit [DecidableRel G.Adj] in
theorem centerCopy_center {v : V} (S : {S : Finset V // S ∈ supportsAt G v}) :
    centerCopy S 1 = v := (exists_centered S.property).choose_spec.1

omit [DecidableRel G.Adj] in
theorem centerCopy_support {v : V} (S : {S : Finset V // S ∈ supportsAt G v}) :
    support (centerCopy S) = S.val := (exists_centered S.property).choose_spec.2

noncomputable def neighborPairs (v : V) : Finset (Finset V) :=
  (G.neighborFinset v).powersetCard 2

theorem neighborPairs_card (degree : ∀ v, G.degree v = 3) (v : V) :
    (neighborPairs (G := G) v).card = 3 := by
  rw [neighborPairs, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, degree]
  decide

noncomputable def pairAt {v : V} (S : {S : Finset V // S ∈ supportsAt G v}) : Finset V :=
  {centerCopy S 0, centerCopy S 2}

theorem pairAt_mem {v : V} (S : {S : Finset V // S ∈ supportsAt G v}) :
    pairAt S ∈ neighborPairs (G := G) v := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro x member
    rcases (by simpa only [pairAt, Finset.mem_insert, Finset.mem_singleton] using member :
      x = centerCopy S 0 ∨ x = centerCopy S 2) with rfl | rfl
    · apply (G.mem_neighborFinset _ _).mpr
      exact (congrArg (fun z => G.Adj z (centerCopy S 0)) (centerCopy_center S)).mp
        (step (centerCopy S) 0).symm
    · apply (G.mem_neighborFinset _ _).mpr
      exact (congrArg (fun z => G.Adj z (centerCopy S 2)) (centerCopy_center S)).mp
        (step (centerCopy S) 1)
  · apply Finset.card_pair
    exact fun eq => (by decide : (0 : Fin 10) ≠ 2) ((centerCopy S).injective eq)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem pair_cases {a b c d : V} (different : a ≠ b)
    (same : ({a, b} : Finset V) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have left : a = c ∨ a = d := by
    have member : a ∈ ({c, d} : Finset V) := by rw [← same]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have right : b = c ∨ b = d := by
    have member : b ∈ ({c, d} : Finset V) := by rw [← same]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  rcases left with left | left <;> rcases right with right | right
  · exact False.elim (different (left.trans right.symm))
  · exact Or.inl ⟨left, right⟩
  · exact Or.inr ⟨left, right⟩
  · exact False.elim (different (left.trans right.symm))

omit [DecidableRel G.Adj] in
theorem pairAt_injective (unique : UniqueTwo G) {v : V} :
    Injective (pairAt (G := G) (v := v)) := by
  intro S T same
  have middle : centerCopy S 1 = centerCopy T 1 :=
    (centerCopy_center S).trans (centerCopy_center T).symm
  change {centerCopy S 0, centerCopy S 2} = {centerCopy T 0, centerCopy T 2} at same
  have different : centerCopy S 0 ≠ centerCopy S 2 :=
    fun eq => (by decide : (0 : Fin 10) ≠ 2) ((centerCopy S).injective eq)
  rcases pair_cases different same with ⟨first, last⟩ | ⟨first, last⟩
  · have eq := unique (centerCopy S) (centerCopy T) first middle last
    exact Subtype.ext ((centerCopy_support S).symm.trans (eq.trans (centerCopy_support T)))
  · have eq := unique (centerCopy S) (reverseTwo (centerCopy T))
      (by change centerCopy S 0 = centerCopy T 2; exact first)
      (by change centerCopy S 1 = centerCopy T 1; exact middle)
      (by change centerCopy S 2 = centerCopy T 0; exact last)
    rw [support_reverseTwo] at eq
    exact Subtype.ext ((centerCopy_support S).symm.trans (eq.trans (centerCopy_support T)))

theorem supportsAt_card_le_three (degree : ∀ v, G.degree v = 3)
    (unique : UniqueTwo G) (v : V) : (supportsAt G v).card ≤ 3 := by
  let f : {S : Finset V // S ∈ supportsAt G v} →
      {P : Finset V // P ∈ neighborPairs (G := G) v} := fun S => ⟨pairAt S, pairAt_mem S⟩
  have injective : Injective f := fun S T eq => pairAt_injective unique (congrArg Subtype.val eq)
  have bound := Fintype.card_le_of_injective f injective
  have left := Fintype.card_of_subtype (supportsAt G v) (fun _ => Iff.rfl)
  have right := Fintype.card_of_subtype (neighborPairs (G := G) v) (fun _ => Iff.rfl)
  rw [left, right, neighborPairs_card degree v] at bound
  exact bound

omit [Fintype V] [DecidableRel G.Adj] in
theorem support_map (g : G ≃g G) (C : Decagon G) :
    support (g.toCopy.comp C) = (support C).image g := by
  simp only [support, Finset.image_image]
  rfl

omit [DecidableRel G.Adj] in
theorem image_mem_supportsAt (g : G ≃g G) {v : V} {S : Finset V}
    (member : S ∈ supportsAt G v) : S.image g ∈ supportsAt G (g v) := by
  obtain ⟨setMember, vertexMember⟩ := Finset.mem_filter.mp member
  apply Finset.mem_filter.mpr
  constructor
  · obtain ⟨C, rfl⟩ := (mem_decagonSets S).mp setMember
    apply (mem_decagonSets _).mpr
    exact ⟨g.toCopy.comp C, (support_map g C).symm⟩
  · exact Finset.mem_image.mpr ⟨v, vertexMember, rfl⟩

omit [DecidableRel G.Adj] in
theorem supportsAt_card_map (g : G ≃g G) (v : V) :
    (supportsAt G v).card = (supportsAt G (g v)).card := by
  apply Finset.card_bij (fun S _ => S.image g)
  · intro S member
    exact image_mem_supportsAt g member
  · intro S _ T _ same
    exact Finset.image_injective g.injective same
  · intro T member
    refine ⟨T.image g.symm, ?_, ?_⟩
    · simpa only [g.symm_apply_apply] using image_mem_supportsAt g.symm member
    · simp only [Finset.image_image, Function.comp_def, g.apply_symm_apply]
      exact Finset.image_id'

omit [DecidableRel G.Adj] in
theorem supportsAt_card_uniform
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y) (v w : V) :
    (supportsAt G v).card = (supportsAt G w).card := by
  obtain ⟨g, eq⟩ := transitive v w
  simpa only [eq] using supportsAt_card_map g v

omit [DecidableRel G.Adj] in
theorem supportsAt_card_pos
    (coverage : ∀ v : V, ∃ C : Decagon G, C 0 = v) (v : V) :
    0 < (supportsAt G v).card := by
  obtain ⟨C, eq⟩ := coverage v
  apply Finset.card_pos.mpr
  refine ⟨support C, Finset.mem_filter.mpr ⟨(mem_decagonSets _).mpr ⟨C, rfl⟩, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, eq⟩

theorem uniform_count [Nonempty V] (degree : ∀ v, G.degree v = 3)
    (unique : UniqueTwo G) (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (coverage : ∀ v : V, ∃ C : Decagon G, C 0 = v) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 3 ∧ ∀ v, (supportsAt G v).card = q := by
  let v : V := Classical.choice inferInstance
  exact ⟨(supportsAt G v).card, supportsAt_card_pos coverage v,
    supportsAt_card_le_three degree unique v, fun w => supportsAt_card_uniform transitive w v⟩

theorem uniform_one_two_three [Nonempty V] (degree : ∀ v, G.degree v = 3)
    (unique : UniqueTwo G) (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (coverage : ∀ v : V, ∃ C : Decagon G, C 0 = v) :
    (∀ v, (supportsAt G v).card = 1) ∨ (∀ v, (supportsAt G v).card = 2) ∨
      (∀ v, (supportsAt G v).card = 3) := by
  obtain ⟨q, positive, bound, count⟩ := uniform_count degree unique transitive coverage
  interval_cases q
  · exact Or.inl count
  · exact Or.inr (Or.inl count)
  · exact Or.inr (Or.inr count)

omit [DecidableRel G.Adj] in
theorem unique_cover_of_one (one : ∀ v, (supportsAt G v).card = 1) (v : V) :
    ∃! S : Finset V, S ∈ decagonSets G ∧ v ∈ S := by
  obtain ⟨S, eq⟩ := Finset.card_eq_one.mp (one v)
  refine ⟨S, ?_, ?_⟩
  · have member : S ∈ supportsAt G v := by rw [eq]; simp
    exact Finset.mem_filter.mp member
  · intro T member
    have member' : T ∈ supportsAt G v := Finset.mem_filter.mpr member
    simpa only [eq, Finset.mem_singleton] using member'

omit [DecidableRel G.Adj] in
theorem supports_disjoint_of_one (one : ∀ v, (supportsAt G v).card = 1)
    {S T : Finset V} (setS : S ∈ decagonSets G) (setT : T ∈ decagonSets G)
    (different : S ≠ T) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro v vertexS vertexT
  obtain ⟨U, _, unique⟩ := unique_cover_of_one one v
  exact different ((unique S ⟨setS, vertexS⟩).trans (unique T ⟨setT, vertexT⟩).symm)

end DecagonIncidence
