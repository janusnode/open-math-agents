import Mathlib

/-! Standalone, kernel-checked C12 intersection and clean-theta extraction.
No vertex-transitive Erdos64 case closure is asserted. -/


/-! Source module: CubicDodecagonIntersection.lean -/

/-! Intersections of shortest dodecagons in graphs of maximum degree three.
Only the finite cyclic-membership combinatorics are specialized to length 12.
No two-path uniqueness or transitivity hypothesis is used. -/

namespace CubicDodecagonIntersection
open SimpleGraph
open Fin.NatCast

/-- Distinct paths cannot have total length smaller than the girth. -/
theorem paths_eq_of_add_lt_girth {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → g ≤ r.length)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hsmall : p.length + q.length < g) : p = q := by
  by_contra hne
  obtain ⟨v, _, _, r, hr, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have := hmin v r hr
  omega

private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private lemma prev_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
private lemma next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

private def forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : ℕ) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

private theorem exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

private theorem exists_short_walk {V : Type*} {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) {x y : V} (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range C := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map C.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

/-- Cubic degree prevents an isolated common vertex of two displayed cycles. -/
theorem common_vertex_has_common_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (C D : (cycleGraph 12).Copy G)
    (i : Fin 12) (hi : C i ∈ Set.range D) :
    C (i+1) ∈ Set.range D ∨ C (i+11) ∈ Set.range D := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨j, hj⟩ := hi
  have hc : C (i+1) ≠ C (i+11) := fun h => next_prev_ne i (C.injective h)
  have hd : D (j+1) ≠ D (j+11) := fun h => next_prev_ne j (D.injective h)
  have hcn : ∀ k, C (i+1) ≠ D k := by intro k h; exact hn.1 ⟨k, h.symm⟩
  have hcp : ∀ k, C (i+11) ≠ D k := by intro k h; exact hn.2 ⟨k, h.symm⟩
  let N : Finset V := {C (i+1), C (i+11), D (j+1), D (j+11)}
  have hN : N.card = 4 := by simp [N, hc, hd, hcn, hcp]
  have hsub : N ⊆ G.neighborFinset (C i) := by
    intro x hx
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (step_adj i))
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (prev_adj i))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (step_adj j))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (prev_adj j))
  have hc := Finset.card_le_card hsub
  have hb := hdeg (C i)
  change (G.neighborFinset (C i)).card ≤ 3 at hb
  omega

/-- The support intersection is exactly one consecutive interval with 1--6 edges. -/
def IntervalPattern (p : Fin 12 → Bool) : Prop :=
  ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
    p i = true ↔ (i-s).val ≤ l.val

instance (p : Fin 12 → Bool) : Decidable (IntervalPattern p) := by
  unfold IntervalPattern
  infer_instance

private theorem exists_boundary (p : Fin 12 → Bool)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false) :
    ∃ s, p s = true ∧ p (s+11) = false := by
  by_contra hn
  push_neg at hn
  have hclosed : ∀ i, p i = true → p (i+11) = true := by
    intro i hi
    exact Bool.eq_true_of_not_eq_false (hn i hi)
  obtain ⟨i, hi⟩ := hsome
  have hstep : ∀ i j : Fin 12, (i-j)+11 = i-(j+1) := by decide
  have hiter : ∀ n : ℕ, p (i-(n : Fin 12)) = true := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have h := hclosed (i-(n : Fin 12)) ih
      rw [hstep] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
  have hend : ∀ i j : Fin 12, i-(((i-j).val : Fin 12)) = j := by decide
  obtain ⟨j, hj⟩ := hmissing
  have h := hiter (i-j).val
  rw [hend] at h
  simp_all

private theorem normalized_interval (p : Fin 12 → Bool)
    (h0 : p 0 = true) (h11 : p 11 = false)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12, p i = true ↔ i.val ≤ l.val := by
  have h10 : p 10 = false := by
    by_contra hn
    exact hgap 10 2 (by decide) (Bool.eq_true_of_not_eq_false hn) h11 h0
  have h9 : p 9 = false := by
    by_contra hn
    exact hgap 9 3 (by decide) (Bool.eq_true_of_not_eq_false hn) h10 h0
  have h8 : p 8 = false := by
    by_contra hn
    exact hgap 8 4 (by decide) (Bool.eq_true_of_not_eq_false hn) h9 h0
  have h7 : p 7 = false := by
    by_contra hn
    exact hgap 7 5 (by decide) (Bool.eq_true_of_not_eq_false hn) h8 h0
  have h1 : p 1 = true := by
    rcases hlocal 0 h0 with h | h
    · exact h
    · simp_all
  by_cases h2 : p 2 = true
  ·
    by_cases h3 : p 3 = true
    ·
      by_cases h4 : p 4 = true
      ·
        by_cases h5 : p 5 = true
        ·
          by_cases h6 : p 6 = true
          · refine ⟨6, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
          · have h6f : p 6 = false := Bool.eq_false_of_not_eq_true h6
            refine ⟨5, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
        · have h5f : p 5 = false := Bool.eq_false_of_not_eq_true h5
          have h6f : p 6 = false := by
            by_contra hn
            exact hgap 4 2 (by decide) h4 h5f (Bool.eq_true_of_not_eq_false hn)
          refine ⟨4, by decide, ?_⟩
          intro i
          fin_cases i <;> simp_all
      · have h4f : p 4 = false := Bool.eq_false_of_not_eq_true h4
        have h5f : p 5 = false := by
          by_contra hn
          exact hgap 3 2 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        have h6f : p 6 = false := by
          by_contra hn
          exact hgap 3 3 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        refine ⟨3, by decide, ?_⟩
        intro i
        fin_cases i <;> simp_all
    · have h3f : p 3 = false := Bool.eq_false_of_not_eq_true h3
      have h4f : p 4 = false := by
        by_contra hn
        exact hgap 2 2 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h5f : p 5 = false := by
        by_contra hn
        exact hgap 2 3 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h6f : p 6 = false := by
        by_contra hn
        exact hgap 2 4 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      refine ⟨2, by decide, ?_⟩
      intro i
      fin_cases i <;> simp_all
  · have h2f : p 2 = false := Bool.eq_false_of_not_eq_true h2
    have h3f : p 3 = false := by
      by_contra hn
      exact hgap 1 2 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h4f : p 4 = false := by
      by_contra hn
      exact hgap 1 3 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h5f : p 5 = false := by
      by_contra hn
      exact hgap 1 4 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h6f : p 6 = false := by
      by_contra hn
      exact hgap 1 5 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    refine ⟨1, by decide, ?_⟩
    intro i
    fin_cases i <;> simp_all

private theorem interval_of_no_short_gap (p : Fin 12 → Bool)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    IntervalPattern p := by
  obtain ⟨s, hs, hprev⟩ := exists_boundary p hsome hmissing
  let q : Fin 12 → Bool := fun i => p (i+s)
  have hq0 : q 0 = true := by simpa [q] using hs
  have hq11 : q 11 = false := by simpa [q,add_comm] using hprev
  have hqlocal : ∀ i, q i = true → q (i+1) = true ∨ q (i+11) = true := by
    intro i hi
    simpa only [q,add_assoc,add_comm,add_left_comm] using hlocal (i+s) hi
  have hqgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      q i = true → q (i+1) = false → q (i+(k.val : Fin 12)) = true → False := by
    intro i k hk hi hn he
    apply hgap (i+s) k hk hi
    · simpa only [q,add_assoc,add_comm,add_left_comm] using hn
    · simpa only [q,add_assoc,add_comm,add_left_comm] using he
  obtain ⟨l, hl, hpat⟩ := normalized_interval q hq0 hq11 hqlocal hqgap
  refine ⟨s,l,hl,?_⟩
  intro i
  simpa only [q,sub_add_cancel] using hpat (i-s)


private theorem forward_path : ∀ i : Fin 12, ∀ k : Fin 6,
    (forward i k.val).IsPath := by
  have h : ∀ i : Fin 12, ∀ k : Fin 6, (forward i k.val).support.Nodup := by decide
  exact fun i k => (Walk.isPath_def _).mpr (h i k)

private theorem forward_first : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
    (forward i k.val).getVert 1 = i+1 := by decide

/-- A dodecagon cannot make an excursion of at most five edges between
vertices of another shortest dodecagon. -/
theorem no_short_gap {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (i : Fin 12) (k : Fin 6)
    (hk : 2 ≤ k.val) (hi : C i ∈ Set.range D)
    (hnext : C (i+1) ∉ Set.range D)
    (hend : C (i+(k.val : Fin 12)) ∈ Set.range D) : False := by
  classical
  let p := (forward i k.val).map C.toHom
  have hp : p.IsPath := (forward_path i k).map C.injective
  obtain ⟨q, hqLen, hqSupport⟩ := exists_short_walk D hi hend
  have hlen : p.length = k.val := by simp [p]
  have he : p = q.bypass := paths_eq_of_add_lt_girth hmin hp q.bypass_isPath (by
    have hb := q.length_bypass_le_length
    have hklt := k.isLt
    omega)
  have hv : p.getVert 1 ∈ Set.range D := by
    rw [he]
    exact hqSupport _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
  have hf : p.getVert 1 = C (i+1) := by
    simp only [p, Walk.getVert_map, forward_first i k hk]
    rfl
  exact hnext (hf ▸ hv)

/-- Any two distinct meeting shortest C12 supports in a graph of maximum
degree three intersect in one cyclic interval of 1--6 edges. -/
theorem intersection_interval {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    (hmeet : ∃ i, C i ∈ Set.range D) :
    ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
      C i ∈ Set.range D ↔ (i-s).val ≤ l.val := by
  classical
  let p : Fin 12 → Bool := fun i => decide (C i ∈ Set.range D)
  have hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true := by
    intro i hi
    simpa only [p, decide_eq_true_eq] using
      common_vertex_has_common_neighbor hdeg C D i (of_decide_eq_true hi)
  have hsome : ∃ i, p i = true := by
    obtain ⟨i, hi⟩ := hmeet
    exact ⟨i, by simpa only [p, decide_eq_true_eq] using hi⟩
  have hmissing : ∃ i, p i = false := by
    by_contra hn
    push_neg at hn
    have hsub : Set.range C ⊆ Set.range D := by
      rintro _ ⟨i, rfl⟩
      have ht : p i = true := Bool.eq_true_of_not_eq_false (hn i)
      exact of_decide_eq_true ht
    apply hne
    apply Set.eq_of_subset_of_ncard_le hsub
    have hc : (Set.range C).ncard = 12 := by
      simpa using Set.ncard_range_of_injective C.injective
    have hd : (Set.range D).ncard = 12 := by
      simpa using Set.ncard_range_of_injective D.injective
    omega
  have hinterval : IntervalPattern p := interval_of_no_short_gap p hlocal hsome hmissing (by
    intro i k hk hi hn he
    exact no_short_gap hmin C D i k hk
      (of_decide_eq_true hi) (of_decide_eq_false hn) (of_decide_eq_true he))
  obtain ⟨s, l, hl, hpat⟩ := hinterval
  exact ⟨s, l, hl, fun i => by simpa only [p, decide_eq_true_eq] using hpat i⟩

end CubicDodecagonIntersection


/-! Source module: FourOverlapCycle16.lean -/

/-! A clean four-edge overlap of two dodecagons gives a C16.
The circular-list constructor is reused from the checked ring-lift proof.
This file assumes the displayed clean overlap explicitly; it does not assert
that arbitrary shortest cycles have that intersection. -/

namespace FourOverlapCycle16
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm


/-- Two C12 copies agreeing on positions 0--4, with precisely these common
vertices, have an actual C16 formed by their two complementary arcs. -/
theorem cycle16_of_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) :
    cycleGraph 16 ⊑ G := by
  have hDoutside : ∀ j : Fin 12, 4 < j.val → D j ∉ Set.range C := by
    intro j hj hmem
    obtain ⟨i, hi⟩ := hmem
    have hi4 := hcommon i ⟨j, hi.symm⟩
    have hij : i = j := D.injective ((heq i hi4).symm.trans hi)
    subst j
    omega
  let A : List (Fin 12) := [4,5,6,7,8,9,10,11,0]
  let B : List (Fin 12) := [11,10,9,8,7,6,5]
  let l : List V := A.map C ++ B.map D
  have hA : A.Nodup := by decide
  have hB : B.Nodup := by decide
  have hdis : List.Disjoint (A.map C) (B.map D) := by
    apply List.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvA
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hvB
    exact hDoutside j (by
      have hb : ∀ j ∈ B, 4 < j.val := by decide
      exact hb j hj) ⟨i, he.symm⟩
  have hnodup : l.Nodup := List.nodup_append.mpr
    ⟨hA.map C.injective, hB.map D.injective, by
      intro a ha b hb he
      subst b
      exact List.disjoint_left.mp hdis ha hb⟩
  have hlen : l.length = 16 := by simp [l,A,B]
  have hpath : l.IsChain G.Adj := by
    dsimp only [l,A,B]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 4 5),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 5 6),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 7),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 0),
      by rw [heq 0 (by decide)]; exact D.toHom.map_rel' (by decide),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 5)⟩
  have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
    change G.Adj (D 5) (C 4)
    rw [heq 4 (by decide)]
    exact D.toHom.map_rel' (by decide)
  obtain ⟨E, _⟩ := cycle_of_circular_list G l (by omega) hnodup hpath hclose
  rw [hlen] at E
  exact ⟨E⟩

/-- The no-C16 hypothesis rules out a maximal clean overlap of four edges. -/
theorem not_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
  h16 (cycle16_of_clean_four_overlap C D heq hcommon)

end FourOverlapCycle16


/-! Source module: DodecagonTheta.lean -/

/-! Repeated two-edge overlap of shortest dodecagons, displayed as a clean
aligned theta patch. No vertex-transitivity or UniqueTwo premise is used.
The arc and reparametrization helpers reuse the checked round-four arguments.
-/

namespace DodecagonTheta
open SimpleGraph Function
open Fin.NatCast

lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

/-- Every two vertices on a dodecagon admit a walk of at most six edges
which remains inside that dodecagon. -/
private theorem exists_short_walk {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

/-- A detour avoiding an edge gives a cycle through that edge, without adding
vertices or increasing the detour length. -/
private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)


/-- A shortest dodecagon has no chord. -/
private theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'

def reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
  if flip then i - j else i + j

private lemma reindex_inj : ∀ i flip, Function.Injective (reindex i flip) := by decide
private lemma reindex_surj : ∀ i flip, Function.Surjective (reindex i flip) := by decide
private lemma reindex_adj : ∀ i flip j k,
    (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (reindex i flip j) (reindex i flip k) := by decide

def reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
  toHom := {
    toFun := fun j => c (reindex i flip j)
    map_rel' := fun {_ _} h => c.toHom.map_rel' (reindex_adj i flip _ _ h)
  }
  injective' := c.injective.comp (reindex_inj i flip)
}

lemma range_reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨reindex i flip j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := reindex_surj i flip j
    exact ⟨k, congrArg c hk⟩


private theorem align_edge {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (D : (cycleGraph 12).Copy G) {x y : V}
    (hx : x ∈ Set.range D) (hy : y ∈ Set.range D) (hxy : G.Adj x y) :
    ∃ B : (cycleGraph 12).Copy G, B 0 = x ∧ B 1 = y ∧ Set.range B = Set.range D := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hij : (cycleGraph 12).Adj i j := (copy_adj_iff hmin D i j).mp (by simpa [hi,hj] using hxy)
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i+1 ∨ j = i+11 := by decide
  rcases ha i j hij with rfl | rfl
  · refine ⟨reparam D i false, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · simpa [reparam,reindex] using hj
  · refine ⟨reparam D i true, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · have he : ∀ i : Fin 12, i-1 = i+11 := by decide
      simpa [reparam,reindex,he] using hj

private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j, hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j := (copy_adj_iff hmin B _ _).mp (by
    rw [← h1,hj]
    exact A.toHom.map_rel' (by
      have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
      exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm

/-- Reparametrize an interval overlap so both displayed cycles agree exactly
on indices 0 through l, and have no other common vertices. -/
theorem align_interval {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (s : Fin 12) (l : Fin 7) (hl : 1 ≤ l.val)
    (hpat : ∀ i : Fin 12, C i ∈ Set.range D ↔ (i-s).val ≤ l.val) :
    ∃ A B : (cycleGraph 12).Copy G,
      Set.range A = Set.range C ∧ Set.range B = Set.range D ∧
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l.val) ∧
      (∀ i : Fin 12, i.val ≤ l.val → A i = B i) := by
  let A := reparam C s false
  have hAR : Set.range A = Set.range C := range_reparam C s false
  have hmem : ∀ i : Fin 12, A i ∈ Set.range D ↔ i.val ≤ l.val := by
    intro i
    change C (s+i) ∈ Set.range D ↔ i.val ≤ l.val
    rw [hpat]
    have he : s+i-s = i := by abel
    rw [he]
  obtain ⟨B,hB0,hB1,hBR⟩ := align_edge hmin D ((hmem 0).mpr (by omega))
    ((hmem 1).mpr (by simpa using hl)) (A.toHom.map_rel' (by decide))
  have hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B := by
    intro i hi
    rw [hBR]
    exact (hmem i).mpr hi
  have h0 : A 0 = B 0 := hB0.symm
  have h1 : A 1 = B 1 := hB1.symm
  have h2 (h : 2 ≤ l.val) : A 2 = B 2 :=
    alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
  have h3 (h : 3 ≤ l.val) : A 3 = B 3 :=
    alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
  have h4 (h : 4 ≤ l.val) : A 4 = B 4 :=
    alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
  have h5 (h : 5 ≤ l.val) : A 5 = B 5 :=
    alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
  have h6 (h : 6 ≤ l.val) : A 6 = B 6 :=
    alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
  refine ⟨A,B,hAR,hBR,?_,?_⟩
  · intro i
    rw [hBR]
    exact hmem i
  · intro i hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi
    · exact h6 hi
    · change 7 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 8 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 9 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 10 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 11 ≤ l.val at hi
      have hlt := l.isLt
      omega

/-- The explicit data of a clean theta formed by two shortest dodecagons.
The shared arm has l edges; the other two arms have 12-l edges each. -/
def CleanTheta {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)

/-- A repeated ordered two-edge path in distinct shortest C12 supports
forces one of the four clean theta overlap lengths 2, 3, 5, 6. -/
theorem clean_theta_of_shared_two_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    (h0 : C 0 = D 0) (h1 : C 1 = D 1) (h2 : C 2 = D 2) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l := by
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne ⟨0,0,h0.symm⟩
  have hsmall : ∀ s : Fin 12, ∀ l : Fin 7,
      (0-s).val ≤ l.val → (1-s).val ≤ l.val → (2-s).val ≤ l.val → 2 ≤ l.val := by decide
  have hl2 : 2 ≤ l.val := hsmall s l
    ((hpat 0).mp ⟨0,h0.symm⟩) ((hpat 1).mp ⟨1,h1.symm⟩) ((hpat 2).mp ⟨2,h2.symm⟩)
  obtain ⟨A,B,_,_,hmem,heq⟩ := align_interval hmin C D s l hl hpat
  have hn4 : l.val ≠ 4 := by
    intro he
    apply h16
    exact FourOverlapCycle16.cycle16_of_clean_four_overlap A B
      (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
  refine ⟨l.val,?_,A,B,hmem,heq⟩
  have hlt := l.isLt
  omega

/-- Failure of ordered two-path uniqueness supplies the same clean theta data. -/
theorem clean_theta_of_not_unique_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l := by
  classical
  push Not at hfail
  obtain ⟨C,D,h0,h1,h2,hne⟩ := hfail
  exact clean_theta_of_shared_two_path hdeg hmin h16 C D hne h0 h1 h2


private lemma cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n, hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

/-- The clean theta alternatives from the actual girth-twelve parent premises.
Connectedness, vertex transitivity, order bounds, and a triple are unnecessary
for this structural extraction. -/
theorem clean_theta_of_forbidden_not_unique_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l :=
  clean_theta_of_not_unique_two (fun v => Nat.le_of_eq (hdeg v))
    (cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hfail

/-- The same extraction with the clean theta displayed directly in the type. -/
theorem theta_data_of_forbidden_not_unique_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
        (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
  simpa only [CleanTheta] using clean_theta_of_forbidden_not_unique_two G
    hdeg hbip h4 h6 h8 h10 h16 hfail

end DodecagonTheta
