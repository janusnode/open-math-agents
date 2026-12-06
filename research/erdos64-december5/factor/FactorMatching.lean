import CycleFactor

/-! The external perfect matching of a cubic graph partitioned into its
unique twelve-cycle supports. This is a structural presentation, not a
dyadic-cycle conclusion. The cubic enumeration and short-path argument
follow the checked round-four decagon modules, specialized correctly to 12. -/

namespace FactorMatching

open SimpleGraph Function Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Cycle (G : SimpleGraph V) := (cycleGraph 12).Copy G
abbrev Cover (G : SimpleGraph V) := ∀ v : V, ∃ C : Cycle G, v ∈ Set.range C
abbrev Unique (G : SimpleGraph V) := ∀ (C D : Cycle G) (v : V),
  v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D

def GirthTwelve (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 12 → ¬ cycleGraph n ⊑ G

theorem girth_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) (ten : ¬ cycleGraph 10 ⊑ G) : GirthTwelve G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight
  · exact odd 4 (by omega)
  · exact ten
  · exact odd 5 (by omega)

private def distance (i j : Fin 12) : ℕ := min (j - i).val (i - j).val
private def forward (i j : Fin 12) : List (Fin 12) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 12, Nat.mod_lt _ (by decide)⟩
private def arc (i j : Fin 12) : List (Fin 12) :=
  if (j - i).val ≤ 6 then forward i j else (forward j i).reverse

private theorem distance_bound : ∀ i j : Fin 12, distance i j ≤ 6 := by decide
private theorem arc_length : ∀ i j : Fin 12, (arc i j).length = distance i j + 1 := by decide
private theorem arc_head : ∀ i j : Fin 12, (arc i j).head? = some i := by decide
private theorem arc_last : ∀ i j : Fin 12, (arc i j).getLast? = some j := by decide
private theorem arc_nodup : ∀ i j : Fin 12, (arc i j).Nodup := by decide
private theorem arc_chain : ∀ i j : Fin 12, (arc i j).IsChain (cycleGraph 12).Adj := by decide

private theorem arc_path (C : Cycle G) (i j : Fin 12) :
    ∃ p : G.Walk (C i) (C j), p.length = distance i j ∧ p.IsPath := by
  let A : List V := (arc i j).map C
  have live : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i j)
  let p := SimpleGraph.Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_copy, p, SimpleGraph.Walk.length_ofSupport,
      A, List.length_map, arc_length, Nat.add_sub_cancel]
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_ofSupport]
    exact (arc_nodup i j).map C.injective

/-- Every twelve-cycle is induced under the girth-twelve premise. -/
theorem copy_adj_index (girth : GirthTwelve G) (C : Cycle G) (i j : Fin 12)
    (edge : G.Adj (C i) (C j)) : (cycleGraph 12).Adj i j := by
  obtain ⟨p, length, path⟩ := arc_path C i j
  have singlePath : edge.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj edge]
  have equal : p = edge.toWalk := by
    by_contra different
    obtain ⟨w, _, _, c, hc, bound⟩ := path.exists_isCycle_length_le_add_of_ne singlePath different
    have limit := distance_bound i j
    have one : edge.toWalk.length = 1 := rfl
    exact girth c.length hc.three_le_length (by omega)
      ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)
  have same := congrArg SimpleGraph.Walk.length equal
  have one : edge.toWalk.length = 1 := rfl
  rw [length, one] at same
  have finite : ∀ i j : Fin 12, distance i j = 1 → (cycleGraph 12).Adj i j := by decide
  exact finite i j same

private theorem next_adj (C : Cycle G) (i : Fin 12) : G.Adj (C i) (C (i + 1)) := by
  have finite : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
  exact C.toHom.map_rel' (finite i)

private theorem previous_adj (C : Cycle G) (i : Fin 12) : G.Adj (C i) (C (i + 11)) := by
  have finite : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
  exact C.toHom.map_rel' (finite i)

section Finite

variable [Fintype V]

noncomputable def locate (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 12 G × Fin 12 :=
  (CycleFactor.coordinates cover unique).symm x

noncomputable def factorOf (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 12 G :=
  (locate cover unique x).1

theorem vertex_locate (cover : Cover G) (unique : Unique G) (x : V) :
    CycleFactor.vertex (locate cover unique x) = x :=
  (CycleFactor.coordinates cover unique).apply_symm_apply x

theorem locate_vertex (cover : Cover G) (unique : Unique G) (p : CycleFactor.Factor 12 G × Fin 12) :
    locate cover unique (CycleFactor.vertex p) = p :=
  (CycleFactor.coordinates cover unique).symm_apply_apply p

theorem factorOf_vertex (cover : Cover G) (unique : Unique G) (F : CycleFactor.Factor 12 G) (i : Fin 12) :
    factorOf cover unique (CycleFactor.vertex (F, i)) = F :=
  congrArg Prod.fst (locate_vertex cover unique (F, i))

theorem mem_factor_iff (cover : Cover G) (unique : Unique G) (x : V) (F : CycleFactor.Factor 12 G) :
    x ∈ F.val ↔ factorOf cover unique x = F := by
  constructor
  · intro member
    have inRepresentative : x ∈ CycleFactor.support (CycleFactor.representative F) :=
      (CycleFactor.representative_support F).symm ▸ member
    obtain ⟨i, value⟩ := (CycleFactor.mem_support _ x).mp inRepresentative
    exact (congrArg (factorOf cover unique) value).symm.trans (factorOf_vertex cover unique F i)
  · intro same
    let p := locate cover unique x
    have member : x ∈ p.1.val := by
      rw [← CycleFactor.representative_support p.1]
      exact (CycleFactor.mem_support _ x).mpr ⟨p.2, vertex_locate cover unique x⟩
    exact same ▸ member

section Cubic

variable [DecidableRel G.Adj]

private theorem cubic_neighbors (degree : ∀ v, G.degree v = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  have subset : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w member
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using member :
      w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
    all_goals exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have card : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  have same : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree, card])
  intro w edge
  have member : w ∈ ({a, b, c} : Finset V) := by rw [same]; exact (G.mem_neighborFinset _ _).mpr edge
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member

theorem exists_unique_outside_copy (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (C : Cycle G) (i : Fin 12) : ∃! w : V, G.Adj (C i) w ∧ ∀ j, w ≠ C j := by
  have different : C (i + 1) ≠ C (i + 11) := by
    intro same
    have finite : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide
    exact finite i (C.injective same)
  let S := ((G.neighborFinset (C i)).erase (C (i + 1))).erase (C (i + 11))
  have nextMember : C (i + 1) ∈ G.neighborFinset (C i) := (G.mem_neighborFinset _ _).mpr (next_adj C i)
  have prevMember : C (i + 11) ∈ (G.neighborFinset (C i)).erase (C (i + 1)) :=
    Finset.mem_erase.mpr ⟨different.symm, (G.mem_neighborFinset _ _).mpr (previous_adj C i)⟩
  have card : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem prevMember, Finset.card_erase_of_mem nextMember,
      SimpleGraph.card_neighborFinset_eq_degree, degree]
  obtain ⟨w, singleton⟩ := Finset.card_eq_one.mp card
  have member : w ∈ S := by rw [singleton]; simp
  have outer := Finset.mem_erase.mp member
  have inner := Finset.mem_erase.mp outer.2
  have edge : G.Adj (C i) w := (G.mem_neighborFinset _ _).mp inner.2
  have outside : ∀ j, w ≠ C j := by
    intro j value
    have adjacency : (cycleGraph 12).Adj i j := copy_adj_index girth C i j (value ▸ edge)
    have finite : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i + 1 ∨ j = i + 11 := by decide
    rcases finite i j adjacency with next | prev
    · exact inner.1 (value.trans (congrArg C next))
    · exact outer.1 (value.trans (congrArg C prev))
  refine ⟨w, ⟨edge, outside⟩, ?_⟩
  intro z properties
  rcases cubic_neighbors degree (next_adj C i) (previous_adj C i) edge different
      (outside _).symm (outside _).symm z properties.1 with next | prev | same
  · exact False.elim (properties.2 _ next)
  · exact False.elim (properties.2 _ prev)
  · exact same

theorem exists_unique_external (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    ∃! y : V, G.Adj x y ∧ factorOf cover unique y ≠ factorOf cover unique x := by
  let p := locate cover unique x
  let C := CycleFactor.representative p.1
  have value : C p.2 = x := vertex_locate cover unique x
  obtain ⟨w, ⟨edge, outside⟩, sole⟩ := exists_unique_outside_copy girth degree C p.2
  have factorW : factorOf cover unique w ≠ p.1 := by
    intro same
    have member : w ∈ p.1.val := (mem_factor_iff cover unique w p.1).mpr same
    have inCopy : w ∈ CycleFactor.support C := (CycleFactor.representative_support p.1).symm ▸ member
    obtain ⟨j, eq⟩ := (CycleFactor.mem_support _ w).mp inCopy
    exact outside j eq.symm
  refine ⟨w, ⟨(congrArg (fun v => G.Adj v w) value).mp edge, factorW⟩, ?_⟩
  intro z properties
  apply sole z
  refine ⟨(congrArg (fun v => G.Adj v z) value).mpr properties.1, ?_⟩
  intro j same
  have factorZ : factorOf cover unique z = p.1 :=
    (congrArg (factorOf cover unique) same).trans (factorOf_vertex cover unique p.1 j)
  exact properties.2 factorZ

noncomputable def external (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) : V :=
  (exists_unique_external cover unique girth degree x).choose

theorem external_adj (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    G.Adj x (external cover unique girth degree x) :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.1

theorem external_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (external cover unique girth degree x) ≠ factorOf cover unique x :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.2

theorem external_eq (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) {x y : V}
    (edge : G.Adj x y) (different : factorOf cover unique y ≠ factorOf cover unique x) :
    external cover unique girth degree x = y :=
  ((exists_unique_external cover unique girth degree x).choose_spec.2 y ⟨edge, different⟩).symm

theorem external_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (external cover unique girth degree) := by
  intro x
  exact external_eq cover unique girth degree (external_adj cover unique girth degree x).symm
    (external_factor_ne cover unique girth degree x).symm

theorem external_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    external cover unique girth degree x ≠ x :=
  (G.ne_of_adj (external_adj cover unique girth degree x)).symm

noncomputable def matching (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) : Equiv.Perm V where
  toFun := external cover unique girth degree
  invFun := external cover unique girth degree
  left_inv := external_involutive cover unique girth degree
  right_inv := external_involutive cover unique girth degree

theorem matching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (matching cover unique girth degree) :=
  external_involutive cover unique girth degree

theorem matching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    matching cover unique girth degree x ≠ x := external_ne cover unique girth degree x

theorem matching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (matching cover unique girth degree x) ≠ factorOf cover unique x :=
  external_factor_ne cover unique girth degree x

theorem neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (F : CycleFactor.Factor 12 G) (i : Fin 12) (y : V) :
    G.Adj (CycleFactor.vertex (F, i)) y ↔
      y = CycleFactor.vertex (F, i + 1) ∨ y = CycleFactor.vertex (F, i + 11) ∨
      y = matching cover unique girth degree (CycleFactor.vertex (F, i)) := by
  let C := CycleFactor.representative F
  have different : C (i + 1) ≠ C (i + 11) := by
    intro same
    have finite : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide
    exact finite i (C.injective same)
  have nextExternal : C (i + 1) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 1)).trans (factorOf_vertex cover unique F i).symm
  have prevExternal : C (i + 11) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 11)).trans (factorOf_vertex cover unique F i).symm
  constructor
  · intro edge
    exact cubic_neighbors degree (next_adj C i) (previous_adj C i)
      (external_adj cover unique girth degree (C i)) different nextExternal prevExternal y edge
  · rintro (rfl | rfl | rfl)
    · exact next_adj C i
    · exact previous_adj C i
    · exact external_adj cover unique girth degree (C i)

noncomputable def coordinateMatching (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Equiv.Perm (CycleFactor.Factor 12 G × Fin 12) :=
  (CycleFactor.coordinates cover unique).trans
    ((matching cover unique girth degree).trans (CycleFactor.coordinates cover unique).symm)

theorem coordinateMatching_vertex (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) :
    CycleFactor.vertex (coordinateMatching cover unique girth degree p) =
      matching cover unique girth degree (CycleFactor.vertex p) :=
  (CycleFactor.coordinates cover unique).apply_symm_apply _

theorem coordinateMatching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (coordinateMatching cover unique girth degree) := by
  intro p
  apply CycleFactor.vertex_injective unique
  rw [coordinateMatching_vertex, coordinateMatching_vertex]
  exact matching_involutive cover unique girth degree (CycleFactor.vertex p)

theorem coordinateMatching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) :
    (coordinateMatching cover unique girth degree p).1 ≠ p.1 := by
  have different := matching_factor_ne cover unique girth degree (CycleFactor.vertex p)
  rw [← coordinateMatching_vertex cover unique girth degree p] at different
  have left := factorOf_vertex cover unique
    (coordinateMatching cover unique girth degree p).1 (coordinateMatching cover unique girth degree p).2
  have right := factorOf_vertex cover unique p.1 p.2
  exact fun same => different (left.trans (same.trans right.symm))

theorem coordinateMatching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) : coordinateMatching cover unique girth degree p ≠ p := by
  intro same
  exact coordinateMatching_factor_ne cover unique girth degree p (congrArg Prod.fst same)

theorem coordinate_neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p q : CycleFactor.Factor 12 G × Fin 12) :
    G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
      q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 11) ∨ q = coordinateMatching cover unique girth degree p := by
  have neighbors := neighbors_iff cover unique girth degree p.1 p.2 (CycleFactor.vertex q)
  constructor
  · intro edge
    rcases neighbors.mp edge with next | previous | matching
    · exact Or.inl (CycleFactor.vertex_injective unique next)
    · exact Or.inr (Or.inl (CycleFactor.vertex_injective unique previous))
    · exact Or.inr (Or.inr (CycleFactor.vertex_injective unique
        (matching.trans (coordinateMatching_vertex cover unique girth degree p).symm)))
  · intro cases
    apply neighbors.mpr
    rcases cases with next | previous | matching
    · exact Or.inl (congrArg CycleFactor.vertex next)
    · exact Or.inr (Or.inl (congrArg CycleFactor.vertex previous))
    · exact Or.inr (Or.inr ((congrArg CycleFactor.vertex matching).trans
        (coordinateMatching_vertex cover unique girth degree p)))

/-- The actual graph has twelve-cycle coordinates and a factor-changing perfect matching. -/
theorem matching_presentation (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    ∃ M : Equiv.Perm (CycleFactor.Factor 12 G × Fin 12),
      Function.Involutive M ∧ (∀ p, M p ≠ p) ∧ (∀ p, (M p).1 ≠ p.1) ∧
      (∀ p q, G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
        q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 11) ∨ q = M p) :=
  ⟨coordinateMatching cover unique girth degree, coordinateMatching_involutive cover unique girth degree,
    coordinateMatching_ne cover unique girth degree, coordinateMatching_factor_ne cover unique girth degree,
    coordinate_neighbors_iff cover unique girth degree⟩

end Cubic
end Finite
end FactorMatching
