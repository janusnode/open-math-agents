import DecagonAntipode

/-! Structural consequences of a unique decagon support through each vertex.
No full solution of the one-support branch is claimed. -/

namespace DecagonQ1

open SimpleGraph Finset Function DecagonCount DecagonIncidence DecagonConnections DecagonAntipode
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev OneSupport (G : SimpleGraph V) : Prop := ∀ v, (supportsAt G v).card = 1

theorem support_eq_at_one (one : OneSupport G) (C D : Decagon G) {v : V}
    (inC : v ∈ Set.range C) (inD : v ∈ Set.range D) : support C = support D := by
  obtain ⟨S, _, unique⟩ := unique_cover_of_one one v
  have pointC : v ∈ support C := by
    simpa only [DecagonIncidence.support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using inC
  have pointD : v ∈ support D := by
    simpa only [DecagonIncidence.support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using inD
  exact (unique (support C) ⟨(mem_decagonSets _).mpr ⟨C, rfl⟩, pointC⟩).trans
    (unique (support D) ⟨(mem_decagonSets _).mpr ⟨D, rfl⟩, pointD⟩).symm

theorem coverage_of_one (one : OneSupport G) (v : V) : ∃ C : Decagon G, C 0 = v := by
  obtain ⟨S, setMember, vertexMember⟩ := (unique_cover_of_one one v).exists
  obtain ⟨C, center, _⟩ := exists_centered (Finset.mem_filter.mpr ⟨setMember, vertexMember⟩)
  refine ⟨rotate C 1, ?_⟩
  change C 1 = v
  exact center

noncomputable def coverCycle (one : OneSupport G) (v : V) : Decagon G :=
  (coverage_of_one one v).choose

theorem coverCycle_center (one : OneSupport G) (v : V) : coverCycle one v 0 = v :=
  (coverage_of_one one v).choose_spec

noncomputable def antipode (one : OneSupport G) (v : V) : V := coverCycle one v 5

theorem antipode_at_copy (girth : GirthTen G) (one : OneSupport G) (C : Decagon G)
    (i : Fin 10) : antipode one (C i) = C (i + 5) := by
  apply antipode_independent girth C (coverCycle one (C i))
  · exact (support_eq_at_one one C (coverCycle one (C i)) ⟨i, rfl⟩
      ⟨0, coverCycle_center one (C i)⟩)
  · exact coverCycle_center one (C i)

theorem antipode_involutive (girth : GirthTen G) (one : OneSupport G) :
    Function.Involutive (antipode one) := by
  intro v
  change antipode one (coverCycle one v 5) = v
  rw [antipode_at_copy girth one]
  have finite : (5 : Fin 10) + 5 = 0 := by decide
  rw [finite]
  exact coverCycle_center one v

theorem antipode_ne (one : OneSupport G) (v : V) : antipode one v ≠ v := by
  intro eq
  have same : coverCycle one v 5 = coverCycle one v 0 := eq.trans (coverCycle_center one v).symm
  exact (by decide : (5 : Fin 10) ≠ 0) ((coverCycle one v).injective same)

theorem antipode_commutes (girth : GirthTen G) (one : OneSupport G)
    (g : G ≃g G) (v : V) : g (antipode one v) = antipode one (g v) := by
  let C := g.toCopy.comp (coverCycle one v)
  have center : C 0 = g v := congrArg g (coverCycle_center one v)
  have opposite := antipode_at_copy girth one C 0
  change antipode one (C 0) = g (coverCycle one v 5) at opposite
  rw [center] at opposite
  exact opposite.symm

theorem two_connections_antipodal (girth : GirthTen G) (one : OneSupport G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    k = i + 5 ∧ l = j + 5 := by
  have cycle := two_connection_cycle C D disjoint i k j l different first second
  have positive := distance_pos i k different
  have leftBound := distance_le_five i k
  have rightBound := distance_le_five j l
  have lower : 10 ≤ distance i k + distance j l + 2 := by
    by_contra bad
    obtain ⟨E, _, _⟩ := cycle
    exact girth _ (by omega) (by omega) ⟨E⟩
  have notTen : distance i k + distance j l + 2 ≠ 10 := by
    intro eq
    have lifted : ∃ E : Decagon G, C i ∈ Set.range E ∧ D j ∈ Set.range E := by
      exact Eq.mp (congrArg (fun n => ∃ E : (cycleGraph n).Copy G,
        C i ∈ Set.range E ∧ D j ∈ Set.range E) eq) cycle
    obtain ⟨E, inC, inD⟩ := lifted
    have same := (support_eq_iff_range_eq E C).mp
      (support_eq_at_one one E C inC ⟨i, rfl⟩)
    have point : D j ∈ Set.range C := same ▸ inD
    obtain ⟨a, eq⟩ := point
    exact disjoint a j eq
  have notEleven : distance i k + distance j l + 2 ≠ 11 := by
    intro eq
    have lifted : cycleGraph 11 ⊑ G := by
      obtain ⟨E, _, _⟩ := cycle
      exact eq ▸ ⟨E⟩
    exact odd 5 (by omega) lifted
  have leftFive : distance i k = 5 := by omega
  have rightFive : distance j l = 5 := by omega
  have finite : ∀ i j : Fin 10, distance i j = 5 → j = i + 5 := by decide
  exact ⟨finite i k leftFive, finite j l rightFive⟩

theorem antipode_adj_in_copy (girth : GirthTen G) (one : OneSupport G)
    (C : Decagon G) (i j : Fin 10) (edge : G.Adj (C i) (C j)) :
    G.Adj (antipode one (C i)) (antipode one (C j)) := by
  rw [antipode_at_copy girth one, antipode_at_copy girth one]
  apply C.toHom.map_rel'
  have finite : ∀ i j : Fin 10, (cycleGraph 10).Adj i j →
      (cycleGraph 10).Adj (i + 5) (j + 5) := by decide
  exact finite i j (copy_adj_index girth C i j edge)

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

theorem outside_neighbor_unique (degree : ∀ v, G.degree v = 3) (C : Decagon G)
    (i : Fin 10) {y z : V} (edgeY : G.Adj (C i) y) (edgeZ : G.Adj (C i) z)
    (outsideY : ∀ j, y ≠ C j) (outsideZ : ∀ j, z ≠ C j) : y = z := by
  have step : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 1) := by decide
  have previous : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 9) := by decide
  have different : C (i + 1) ≠ C (i + 9) := by
    intro eq
    have finite : ∀ i : Fin 10, i + 1 ≠ i + 9 := by decide
    exact finite i (C.injective eq)
  rcases cubic_neighbors degree (C.toHom.map_rel' (step i))
      (C.toHom.map_rel' (previous i)) edgeZ different (outsideZ _).symm (outsideZ _).symm y edgeY
      with eq | eq | eq
  · exact False.elim (outsideY _ eq)
  · exact False.elim (outsideY _ eq)
  · exact eq

theorem antipode_preserves_adj_of_two_connections (girth : GirthTen G) (one : OneSupport G)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    ∀ x y, G.Adj x y → G.Adj (antipode one x) (antipode one y) := by
  obtain ⟨left, right⟩ := two_connections_antipodal girth one odd C D disjoint i k j l
    different first second
  have opposite : G.Adj (antipode one (C i)) (antipode one (D j)) := by
    rw [antipode_at_copy girth one, antipode_at_copy girth one, ← left, ← right]
    exact second
  intro x y edge
  obtain ⟨g, center⟩ := transitive (C i) x
  let E : Decagon G := g.toCopy.comp C
  have eCenter : E i = x := center
  by_cases member : ∃ t : Fin 10, E t = y
  · obtain ⟨t, value⟩ := member
    have inside := antipode_adj_in_copy girth one E i t (by
      rw [eCenter, value]
      exact edge)
    rwa [eCenter, value] at inside
  · have outsideY : ∀ t, y ≠ E t := by
      intro t eq
      exact member ⟨t, eq.symm⟩
    have outsideZ : ∀ t, g (D j) ≠ E t := by
      intro t eq
      exact disjoint t j (g.injective eq).symm
    have same : y = g (D j) := outside_neighbor_unique degree E i
      (by rw [eCenter]; exact edge) (g.toHom.map_rel' first) outsideY outsideZ
    have mapped := g.toHom.map_rel' opposite
    change G.Adj (g (antipode one (C i))) (g (antipode one (D j))) at mapped
    rw [antipode_commutes girth one g, antipode_commutes girth one g, center] at mapped
    rwa [← same] at mapped

def NoCentralInvolution (G : SimpleGraph V) : Prop :=
  ¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
    (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))

theorem no_two_connections (girth : GirthTen G) (one : OneSupport G)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (noInvolution : NoCentralInvolution G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) : False := by
  have preserves := antipode_preserves_adj_of_two_connections girth one degree transitive odd
    C D disjoint i k j l different first second
  have involutive := antipode_involutive girth one
  let σ : G ≃g G := {
    toEquiv := {
      toFun := antipode one
      invFun := antipode one
      left_inv := involutive
      right_inv := involutive }
    map_rel_iff' := by
      intro a b
      constructor
      · intro edge
        change G.Adj (antipode one a) (antipode one b) at edge
        have back := preserves _ _ edge
        exact (congrArg₂ G.Adj (involutive a) (involutive b)).mp back
      · exact preserves a b }
  apply noInvolution
  refine ⟨σ, ?_, involutive, ?_⟩
  · intro eq
    have same := congrArg (fun f : G ≃g G => f (C i)) eq
    exact antipode_ne one (C i) same
  · intro a b
    obtain ⟨g, value⟩ := transitive a b
    exact ⟨g, value, antipode_commutes girth one g⟩

theorem crossPorts_card_le_one (girth : GirthTen G) (one : OneSupport G)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (noInvolution : NoCentralInvolution G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j) : (crossPorts C D).card ≤ 1 := by
  by_contra bad
  obtain ⟨i, hi, k, hk, different⟩ := Finset.one_lt_card.mp (by omega : 1 < (crossPorts C D).card)
  obtain ⟨j, first⟩ := (mem_crossPorts C D i).mp hi
  obtain ⟨l, second⟩ := (mem_crossPorts C D k).mp hk
  exact no_two_connections girth one degree transitive odd noInvolution C D disjoint i k j l
    different first second

omit [DecidableRel G.Adj] in
theorem disjoint_of_support_ne (one : OneSupport G) (C D : Decagon G)
    (different : support C ≠ support D) : ∀ i j, C i ≠ D j := by
  intro i j eq
  exact different (support_eq_at_one one C D ⟨i, rfl⟩ ⟨j, eq.symm⟩)

/-- In the one-support branch, distinct decagon supports have at most one joining edge. -/
theorem connections_unique_of_support_ne (girth : GirthTen G) (one : OneSupport G)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (noInvolution : NoCentralInvolution G)
    (C D : Decagon G) (different : support C ≠ support D)
    (i k j l : Fin 10) (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    i = k ∧ j = l := by
  have disjoint := disjoint_of_support_ne one C D different
  by_cases same : i = k
  · subst k
    have targets : D j = D l := outside_neighbor_unique degree C i first second
      (fun t eq => disjoint t j eq.symm) (fun t eq => disjoint t l eq.symm)
    exact ⟨rfl, D.injective targets⟩
  · exact False.elim (no_two_connections girth one degree transitive odd noInvolution
      C D disjoint i k j l same first second)

theorem crossPorts_card_le_one_of_support_ne (girth : GirthTen G) (one : OneSupport G)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (noInvolution : NoCentralInvolution G)
    (C D : Decagon G) (different : support C ≠ support D) : (crossPorts C D).card ≤ 1 :=
  crossPorts_card_le_one girth one degree transitive odd noInvolution C D
    (disjoint_of_support_ne one C D different)

end Cubic

end DecagonQ1
