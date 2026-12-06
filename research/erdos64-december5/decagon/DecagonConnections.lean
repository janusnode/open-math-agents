import DecagonIncidence

/-! Connections between vertex-disjoint decagons. The list-to-cycle helper
is adapted from the checked round-three `Erdos64HexagonRing.cycle_of_ring`,
which credits the Apache-2.0 Erdős64 reduction R4 for the cyclic-list primitive. -/

namespace DecagonConnections

open SimpleGraph Finset Function DecagonCount DecagonIncidence
open scoped Classical

def distance (i j : Fin 10) : ℕ := min (j - i).val (i - j).val

def forward (i j : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 10, Nat.mod_lt _ (by decide)⟩

def arc (i j : Fin 10) : List (Fin 10) :=
  if (j - i).val ≤ 5 then forward i j else (forward j i).reverse

theorem distance_pos : ∀ i j : Fin 10, i ≠ j → 1 ≤ distance i j := by decide
theorem distance_le_five : ∀ i j : Fin 10, distance i j ≤ 5 := by decide
theorem distance_symm : ∀ i j : Fin 10, distance i j = distance j i := by decide

set_option maxRecDepth 100000 in
theorem distance_perimeter : ∀ i j k : Fin 10,
    distance i j + distance j k + distance k i ≤ 10 := by decide

theorem arc_length : ∀ i j : Fin 10, (arc i j).length = distance i j + 1 := by decide
theorem arc_nonempty : ∀ i j : Fin 10, arc i j ≠ [] := by decide
theorem arc_head : ∀ i j : Fin 10, (arc i j).head? = some i := by decide
theorem arc_last : ∀ i j : Fin 10, (arc i j).getLast? = some j := by decide
theorem arc_nodup : ∀ i j : Fin 10, (arc i j).Nodup := by decide
theorem arc_chain : ∀ i j : Fin 10, (arc i j).IsChain (cycleGraph 10).Adj := by decide

private theorem cycle_of_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by
        rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

theorem two_connection_cycle {V : Type*} {G : SimpleGraph V} (C D : Decagon G)
    (disjoint : ∀ i j, C i ≠ D j) (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    ∃ E : (cycleGraph (distance i k + distance j l + 2)).Copy G,
      C i ∈ Set.range E ∧ D j ∈ Set.range E := by
  let A : List V := (arc i k).map C
  let B : List V := (arc l j).map D
  have aLive : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have bLive : B ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [B, List.length_map, arc_length, List.length_nil] at bad
    omega
  have aHead : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have aLast : A.getLast? = some (C k) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have bHead : B.head? = some (D l) := by simp only [B, List.head?_map, arc_head, Option.map_some]
  have bLast : B.getLast? = some (D j) := by
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have length : (A ++ B).length = distance i k + distance j l + 2 := by
    simp only [A, B, List.length_append, List.length_map, arc_length, distance_symm l j]
    omega
  have distinct : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(arc_nodup i k).map C.injective, (arc_nodup l j).map D.injective, ?_⟩
    intro x memberA y memberB same
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp memberA
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp memberB
    exact disjoint a b same
  have aChain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i k)
  have bChain : B.IsChain G.Adj := List.isChain_map_of_isChain D
    (fun _ _ h => D.toHom.map_rel' h) (arc_chain l j)
  have chain : (A ++ B).IsChain G.Adj := aChain.append bChain (by
    intro x hx y hy
    rw [aLast] at hx
    rw [bHead] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst x
    subst y
    exact second)
  have head : (A ++ B).head? = some (C i) := by
    rw [List.head?_append_of_ne_nil A aLive]
    exact aHead
  have last : (A ++ B).getLast? = some (D j) := by
    rw [List.getLast?_append_of_ne_nil A bLive]
    exact bLast
  have close (h : A ++ B ≠ []) : G.Adj ((A ++ B).getLast h) ((A ++ B).head h) := by
    have hLast : (A ++ B).getLast h = D j :=
      Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans last)
    have hHead : (A ++ B).head h = C i :=
      Option.some.inj ((List.head?_eq_some_head h).symm.trans head)
    rw [hLast, hHead]
    exact first.symm
  have large : 3 ≤ (A ++ B).length := by
    rw [length]
    have positive := distance_pos i k different
    omega
  obtain ⟨E, range⟩ := cycle_of_list G (A ++ B) large distinct chain close
  rw [← length]
  refine ⟨E, (range _).mpr ?_, (range _).mpr ?_⟩
  · exact List.mem_append_left _ (List.mem_of_mem_head? (by rw [aHead]; rfl))
  · exact List.mem_append_right _ (List.mem_of_mem_getLast? (by rw [bLast]; rfl))

theorem port_distance_sum {V : Type*} {G : SimpleGraph V} (short : NoShortCycles G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    7 ≤ distance i k + distance j l := by
  obtain ⟨E, _, _⟩ := two_connection_cycle C D disjoint i k j l different first second
  have positive := distance_pos i k different
  by_contra bad
  exact short _ (by omega) (by omega) ⟨E⟩

theorem no_three_connections {V : Type*} {G : SimpleGraph V} (short : NoShortCycles G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j)
    (i : Fin 3 ↪ Fin 10) (j : Fin 3 → Fin 10) (edges : ∀ k, G.Adj (C (i k)) (D (j k))) : False := by
  have a := port_distance_sum short C D disjoint (i 0) (i 1) (j 0) (j 1)
    (i.injective.ne (by decide)) (edges 0) (edges 1)
  have b := port_distance_sum short C D disjoint (i 1) (i 2) (j 1) (j 2)
    (i.injective.ne (by decide)) (edges 1) (edges 2)
  have c := port_distance_sum short C D disjoint (i 2) (i 0) (j 2) (j 0)
    (i.injective.ne (by decide)) (edges 2) (edges 0)
  have left := distance_perimeter (i 0) (i 1) (i 2)
  have right := distance_perimeter (j 0) (j 1) (j 2)
  omega

noncomputable def crossPorts {V : Type*} {G : SimpleGraph V} (C D : Decagon G) : Finset (Fin 10) :=
  Finset.univ.filter fun i => ∃ j, G.Adj (C i) (D j)

theorem mem_crossPorts {V : Type*} {G : SimpleGraph V} (C D : Decagon G) (i : Fin 10) :
    i ∈ crossPorts C D ↔ ∃ j, G.Adj (C i) (D j) := by
  simp only [crossPorts, Finset.mem_filter, Finset.mem_univ, true_and]

theorem crossPorts_card_le_two {V : Type*} {G : SimpleGraph V} (short : NoShortCycles G)
    (C D : Decagon G) (disjoint : ∀ i j, C i ≠ D j) : (crossPorts C D).card ≤ 2 := by
  by_contra bad
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega :
    2 < (crossPorts C D).card)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hc).2
  let I : Fin 3 ↪ Fin 10 := {
    toFun := fun t => if t = 0 then a else if t = 1 then b else c
    inj' := by
      intro u v eq
      fin_cases u <;> fin_cases v <;> simp_all }
  let J : Fin 3 → Fin 10 := fun t => if t = 0 then x else if t = 1 then y else z
  apply no_three_connections short C D disjoint I J
  intro t
  fin_cases t
  · change G.Adj (C a) (D x)
    exact hx
  · change G.Adj (C b) (D y)
    exact hy
  · change G.Adj (C c) (D z)
    exact hz

end DecagonConnections
