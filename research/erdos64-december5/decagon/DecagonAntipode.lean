import DecagonConnections

/-! The antipodal vertex of an induced decagon support is intrinsic. -/

namespace DecagonAntipode

open SimpleGraph Finset Function DecagonCount DecagonIncidence DecagonConnections
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

def GirthTen (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 10 → ¬ cycleGraph n ⊑ G

theorem short_paths_eq (girth : GirthTen G) {u v : V}
    (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (length : p.length + q.length ≤ 9) : p = q := by
  by_contra ne
  obtain ⟨w, _, _, c, hc, bound⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact girth c.length hc.three_le_length (by omega)
    ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)

theorem girthTen_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) : GirthTen G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight
  · exact odd 4 (by omega)

theorem girth_short (girth : GirthTen G) : NoShortCycles G :=
  fun n three bound => girth n three (by omega)

theorem arc_path (C : Decagon G) (i j : Fin 10) :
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

theorem distance_eq_one_of_adj (girth : GirthTen G) (C : Decagon G)
    (i j : Fin 10) (edge : G.Adj (C i) (C j)) : distance i j = 1 := by
  obtain ⟨p, length, path⟩ := arc_path C i j
  have singlePath : edge.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj edge]
  have eq := short_paths_eq girth p edge.toWalk path singlePath (by
    have bound := distance_le_five i j
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    omega)
  have same := congrArg SimpleGraph.Walk.length eq
  simpa only [length, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil] using same

theorem copy_adj_index (girth : GirthTen G) (C : Decagon G)
    (i j : Fin 10) (edge : G.Adj (C i) (C j)) : (cycleGraph 10).Adj i j := by
  have finite : ∀ i j : Fin 10, distance i j = 1 → (cycleGraph 10).Adj i j := by decide
  exact finite i j (distance_eq_one_of_adj girth C i j edge)

theorem antipode_independent (girth : GirthTen G) (C D : Decagon G)
    (same : support C = support D) (i : Fin 10) (center : D 0 = C i) :
    D 5 = C (i + 5) := by
  have member : D 5 ∈ support C := by
    rw [same]
    exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
  obtain ⟨j, _, value⟩ := Finset.mem_image.mp member
  by_cases antipodal : j = i + 5
  · exact value.symm.trans (congrArg C antipodal)
  · have finite : ∀ i j : Fin 10, j ≠ i + 5 → distance i j ≤ 4 := by decide
    have bound := finite i j antipodal
    obtain ⟨p, plen, ppath⟩ := arc_path C i j
    obtain ⟨q, qlen, qpath⟩ := arc_path D 0 5
    have five : distance (0 : Fin 10) 5 = 5 := by decide
    rw [five] at qlen
    have eq := short_paths_eq girth p (q.copy center value.symm) ppath
      ((SimpleGraph.Walk.isPath_copy _ _ _).mpr qpath) (by
        simp only [SimpleGraph.Walk.length_copy]
        omega)
    have sameLength := congrArg SimpleGraph.Walk.length eq
    rw [SimpleGraph.Walk.length_copy, plen, qlen] at sameLength
    omega

end DecagonAntipode
