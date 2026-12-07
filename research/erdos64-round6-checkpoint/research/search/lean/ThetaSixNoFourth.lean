import ThetaPublic

/-! A fourth shortest dodecagon through a six-arm theta endpoint forces
an overlap of length two, three or five. The short-walk/chordlessness
primitive follows the verified DodecagonTheta argument; finite interval
compatibility is independently checked here. -/
namespace ThetaSixNoFourth
open SimpleGraph Function
open Fin.NatCast

private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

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


theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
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

def interval (s : Fin 12) (long : Bool) (i : Fin 12) : Prop :=
  (i-s).val ≤ if long then 6 else 1

instance (s : Fin 12) (long : Bool) (i : Fin 12) : Decidable (interval s long i) := by
  unfold interval
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- No three intervals of one or six edges have the required theta compatibility
and use exactly two of the three branch neighbors. -/
theorem interval_obstruction : ∀ sA sB sT : Fin 12, ∀ a b t : Bool,
    interval sA a 0 → interval sB b 0 → interval sT t 0 →
    (∀ i : Fin 12, i.val≤6 → (interval sA a i ↔ interval sB b i)) →
    (∀ i : Fin 12, interval sT t i ↔
      if i.val≤6 then interval sA a (0-i) else interval sB b i) →
    ((interval sA a 1 ∧ interval sA a 11) ∨
      (interval sA a 1 ∧ interval sB b 11) ∨
      (interval sA a 11 ∧ interval sB b 11)) →
    ¬ (interval sA a 1 ∧ interval sA a 11 ∧ interval sB b 11) → False := by
  decide

private theorem small_or_interval {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn : ¬ ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DodecagonTheta.CleanTheta G l)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ v, v∈Set.range C ∧ v∈Set.range D) :
    ∃ s : Fin 12, ∃ long : Bool, ∀ i : Fin 12,
      C i∈Set.range D ↔ interval s long i := by
  have hmeet' : ∃ i, C i∈Set.range D := by
    obtain ⟨v,⟨i,hi⟩,hd⟩ := hmeet
    exact ⟨i,hi.symm ▸ hd⟩
  obtain ⟨s,l,hl,hpat⟩ :=
    CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne hmeet'
  have hsmall : l.val≠2 ∧ l.val≠3 ∧ l.val≠5 := by
    have hnot (h : l.val=2 ∨ l.val=3 ∨ l.val=5) : False := by
      obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
      exact hn ⟨l.val,h,A,B,hmem,heq⟩
    exact ⟨fun h => hnot (Or.inl h),fun h => hnot (Or.inr (Or.inl h)),
      fun h => hnot (Or.inr (Or.inr h))⟩
  have hfour : l.val≠4 := by
    intro h4
    obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
    apply h16
    exact FourOverlapCycle16.cycle16_of_clean_four_overlap A B
      (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
  have hlen : l.val=1 ∨ l.val=6 := by have hlt := l.isLt; omega
  rcases hlen with hlen | hlen
  · exact ⟨s,false,by simpa [interval,hlen] using hpat⟩
  · exact ⟨s,true,by simpa [interval,hlen] using hpat⟩

/-- The exact local fourth-cycle obstruction. No transitivity is assumed here. -/
theorem fourth_cycle_forces_smaller {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (A B T : (cycleGraph 12).Copy G)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤6)
    (heq : ∀ i : Fin 12, i.val≤6 → A i=B i)
    (hT : ∀ i : Fin 12, T i=if i.val≤6 then A (0-i) else B i)
    (E : (cycleGraph 12).Copy G) (hE0 : A 0∈Set.range E)
    (hEA : Set.range E≠Set.range A) (hEB : Set.range E≠Set.range B)
    (hET : Set.range E≠Set.range T) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DodecagonTheta.CleanTheta G l := by
  classical
  by_contra hn
  have hT0 : T 0=A 0 := by simpa using hT 0
  obtain ⟨sA,a,hA⟩ := small_or_interval hdeg hmin h16 hn A E hEA.symm
    ⟨A 0,⟨0,rfl⟩,hE0⟩
  obtain ⟨sB,b,hB⟩ := small_or_interval hdeg hmin h16 hn B E hEB.symm
    ⟨A 0,⟨0,(heq 0 (by decide)).symm⟩,hE0⟩
  obtain ⟨sT,t,hTs⟩ := small_or_interval hdeg hmin h16 hn T E hET.symm
    ⟨A 0,⟨0,hT0⟩,hE0⟩
  have hcompatAB : ∀ i : Fin 12, i.val≤6 →
      (interval sA a i ↔ interval sB b i) := by
    intro i hi
    rw [←hA i,←hB i,heq i hi]
  have hcompatT : ∀ i : Fin 12, interval sT t i ↔
      if i.val≤6 then interval sA a (0-i) else interval sB b i := by
    intro i
    rw [←hTs i,hT i]
    split_ifs with hi
    · exact hA (0-i)
    · exact hB i
  have hnA : A 1≠A 11 := fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
  have hnB : A 1≠B 11 := by
    rw [heq 1 (by decide)]
    exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
  have hnAB : A 11≠B 11 := by
    intro h
    have hh := (hmem 11).mp ⟨11,h.symm⟩
    omega
  have hNsub : ({A 1,A 11,B 11} : Finset V) ⊆ G.neighborFinset (A 0) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
    · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
    · rw [heq 0 (by decide)]
      exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    symm
    apply Finset.eq_of_subset_of_card_le hNsub
    have hc : ({A 1,A 11,B 11} : Finset V).card=3 := by simp [hnA,hnB,hnAB]
    rw [hc]
    exact hdeg (A 0)
  obtain ⟨k,hk⟩ := hE0
  have htwoNe : E (k+1)≠E (k+11) := by
    intro h
    have hf : ∀ k : Fin 12, k+1≠k+11 := by decide
    exact hf k (E.injective h)
  have hused (j : Fin 12) (hj : (cycleGraph 12).Adj k j) :
      E j=A 1 ∨ E j=A 11 ∨ E j=B 11 := by
    have hm : E j∈G.neighborFinset (A 0) :=
      (G.mem_neighborFinset _ _).mpr (by rw [←hk]; exact E.toHom.map_rel' hj)
    rw [hN] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hnext : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+1) := by decide
  have hprev : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+11) := by decide
  have hx := hused (k+1) (hnext k)
  have hy := hused (k+11) (hprev k)
  have hsome : (A 1∈Set.range E ∧ A 11∈Set.range E) ∨
      (A 1∈Set.range E ∧ B 11∈Set.range E) ∨
      (A 11∈Set.range E ∧ B 11∈Set.range E) := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    all_goals first
      | exact False.elim (htwoNe (hx.trans hy.symm))
      | exact Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩
      | exact Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩
      | exact Or.inr (Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
      | exact Or.inr (Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
      | exact Or.inr (Or.inr ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
      | exact Or.inr (Or.inr ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
  have hnotall : ¬ (A 1∈Set.range E ∧ A 11∈Set.range E ∧ B 11∈Set.range E) := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩
    have hia : (cycleGraph 12).Adj k i := (copy_adj_iff hmin E k i).mp
      (by rw [hk,hi]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hja : (cycleGraph 12).Adj k j := (copy_adj_iff hmin E k j).mp
      (by rw [hk,hj]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hla : (cycleGraph 12).Adj k l := (copy_adj_iff hmin E k l).mp
      (by rw [hk,hl]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hfinite : ∀ k i j l : Fin 12, (cycleGraph 12).Adj k i →
        (cycleGraph 12).Adj k j → (cycleGraph 12).Adj k l → i=j ∨ i=l ∨ j=l := by decide
    rcases hfinite k i j l hia hja hla with hij | hil | hjl
    · exact hnA (hi.symm.trans (hij ▸ hj))
    · exact hnB (hi.symm.trans (hil ▸ hl))
    · exact hnAB (hj.symm.trans (hjl ▸ hl))
  apply interval_obstruction sA sB sT a b t
    ((hA 0).mp ⟨k,hk⟩) ((hB 0).mp (by rw [←heq 0 (by decide)]; exact ⟨k,hk⟩))
    ((hTs 0).mp (by rw [hT0]; exact ⟨k,hk⟩)) hcompatAB hcompatT
  · simpa only [←hA 1,←hA 11,←hB 11] using hsome
  · simpa only [←hA 1,←hA 11,←hB 11] using hnotall

#print axioms interval_obstruction
#print axioms fourth_cycle_forces_smaller
end ThetaSixNoFourth

