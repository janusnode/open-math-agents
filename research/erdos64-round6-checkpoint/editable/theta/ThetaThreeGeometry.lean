import ThetaThreeMatching
import DodecagonArcs
import ShortDetourCycle
import DodecagonSupport
import CleanDodecagonChain

/-! Geometric consequences of the canonical matching and absence of theta5. -/
namespace ThetaThreeGeometry
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

theorem aligned_overlap_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7) (hl : 1≤l.val)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤l.val) :
    l.val=1 ∨ l.val=3 ∨ l.val=5 := by
  have hM0 : mate hm (A 0)=A 1 := by
    rcases mate_on_cycle hm hmin A 0 with h | h
    · exact h
    · have hx := mate_mem hm B ((hmem 0).mpr (by omega))
      rw [h] at hx
      have := (hmem 11).mp hx
      have := l.isLt
      omega
  let k : Fin 12 := ⟨l.val,by have := l.isLt; omega⟩
  have hEnd : mate hm (A k)=A (k+11) := by
    rcases mate_on_cycle hm hmin A k with h | h
    · have hx := mate_mem hm B ((hmem k).mpr (by simp [k]))
      rw [h] at hx
      have hh := (hmem (k+1)).mp hx
      have hk1 : (k+1).val=l.val+1 := by
        rw [Fin.val_add_one_of_lt' (by dsimp [k]; have := l.isLt; omega)]
      rw [hk1] at hh
      omega
    · exact h
  have hM1 : ¬mate hm (A 1)=A 2 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 0).mp h hM0
  have hM2 : mate hm (A 2)=A 3 := (mate_forward_iff hm hvt hmin A 1).mpr hM1
  have hM3 : ¬mate hm (A 3)=A 4 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 2).mp h hM2
  have hM4 : mate hm (A 4)=A 5 := (mate_forward_iff hm hvt hmin A 3).mpr hM3
  have hM5 : ¬mate hm (A 5)=A 6 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 4).mp h hM4
  have hM6 : mate hm (A 6)=A 7 := (mate_forward_iff hm hvt hmin A 5).mpr hM5
  fin_cases l
  · change 1≤0 at hl
    omega
  · exact Or.inl rfl
  · have hh : mate hm (A 2)=A 1 := by simpa [k] using hEnd
    exact False.elim ((by decide : (3 : Fin 12)≠1) (A.injective (hM2.symm.trans hh)))
  · exact Or.inr (Or.inl rfl)
  · have hh : mate hm (A 4)=A 3 := by simpa [k] using hEnd
    exact False.elim ((by decide : (5 : Fin 12)≠3) (A.injective (hM4.symm.trans hh)))
  · exact Or.inr (Or.inr rfl)
  · have hh : mate hm (A 6)=A 5 := by simpa [k] using hEnd
    exact False.elim ((by decide : (7 : Fin 12)≠5) (A.injective (hM6.symm.trans hh)))

theorem small_intersection_pattern {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ i, C i∈Set.range D) :
    ∃ s : Fin 12, ∀ i : Fin 12, C i∈Set.range D → (i-s).val≤3 := by
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne hmeet
  obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
  have hodd := aligned_overlap_odd hm hvt hmin A B l hl hmem
  have hle : l.val≤3 := by
    rcases hodd with h | h | h
    · omega
    · omega
    · apply False.elim
      apply hno5
      exact ⟨A,B,by simpa only [h] using hmem,by simpa only [h] using heq⟩
  exact ⟨s,fun i hi => (hpat i).mp hi |>.trans hle⟩

theorem intersection_cover_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ i, C i∈Set.range D) :
    ∃ S : Finset V, S.card≤4 ∧
      ∀ v, v∈Set.range C → v∈Set.range D → v∈S := by
  classical
  obtain ⟨s,hs⟩ := small_intersection_pattern hm hdeg hvt hmin hno5 C D hne hmeet
  let I : Finset (Fin 12) := Finset.univ.filter (fun i => (i-s).val≤3)
  have hI : I.card=4 := by
    have hf : ∀ s : Fin 12, (Finset.univ.filter (fun i : Fin 12 => (i-s).val≤3)).card=4 := by decide
    exact hf s
  refine ⟨I.image C,?_,?_⟩
  · calc
      _ ≤ I.card := Finset.card_image_le
      _ = 4 := hI
  · rintro v ⟨i,rfl⟩ hvD
    exact Finset.mem_image.mpr ⟨i,by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs i hvD,rfl⟩

theorem five_common_force_equal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G)
    (h : ∀ i : Fin 5, C (10+(i : Fin 12))∈Set.range D) : Set.range C=Set.range D := by
  by_contra hne
  obtain ⟨s,hs⟩ := small_intersection_pattern hm hdeg hvt hmin hno5 C D hne ⟨10,h 0⟩
  have hf : ∀ s : Fin 12, ¬∀ i : Fin 5, (10+(i : Fin 12)-s).val≤3 := by decide
  exact hf s (fun i => hs _ (h i))

/-- A matching-edge cell contains at most one distinct C12 support. -/
theorem cell_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1)
    (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
    (h11 : C 11∈Set.range D) (h2 : C 2∈Set.range D) :
    Set.range C=Set.range D := by
  have hM11 : mate hm (C 11)=C 10 := by
    rcases mate_on_cycle hm hmin C 11 with h | h
    · have hh : mate hm (C 11)=C 0 := h
      have hr : mate hm (C 0)=C 11 := by rw [← hh,mate_involution hm hvt]
      exact False.elim ((by decide : (1 : Fin 12)≠11) (C.injective (hM.symm.trans hr)))
    · exact h
  have h10 : C 10∈Set.range D := by simpa only [hM11] using mate_mem hm D h11
  apply five_common_force_equal hm hdeg hvt hmin hno5 C D
  intro i
  fin_cases i
  · exact h10
  · exact h11
  · exact h0
  · exact h1
  · exact h2

theorem edge_intersection_of_divergence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C D : (cycleGraph 12).Copy G) (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
    (hn11 : C 11∉Set.range D) (hn2 : C 2∉Set.range D) :
    ∀ i : Fin 12, C i∈Set.range D ↔ i=0 ∨ i=1 := by
  have hne : Set.range C≠Set.range D := by
    intro h
    exact hn11 (h ▸ (show C 11∈Set.range C from ⟨11,rfl⟩))
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne ⟨0,h0⟩
  have hf : ∀ s : Fin 12, ∀ l : Fin 7, 1≤l.val →
      (0-s).val≤l.val → (1-s).val≤l.val →
      ¬(11-s).val≤l.val → ¬(2-s).val≤l.val →
      ∀ i : Fin 12, (i-s).val≤l.val ↔ i=0 ∨ i=1 := by decide
  intro i
  rw [hpat i]
  exact hf s l hl ((hpat 0).mp h0) ((hpat 1).mp h1)
    (fun h => hn11 ((hpat 11).mpr h)) (fun h => hn2 ((hpat 2).mpr h)) i

theorem outer_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v≤3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (a b : (cycleGraph 12).Copy G) {x y : V}
    (hx : x∈Set.range a) (hy : y∈Set.range b) (hxy : G.Adj x y)
    (hyNotA : y∉Set.range a) (hxNotB : x∉Set.range b) :
    Disjoint (Set.range a) (Set.range b) := by
  classical
  apply Set.disjoint_left.mpr
  intro w hwa hwb
  obtain ⟨pa,hpaLen,hpaS⟩ := DodecagonArcs.exists_short_walk a hx hwa
  obtain ⟨pb,hpbLen,hpbS⟩ := DodecagonArcs.exists_short_walk b hy hwb
  have hpaAvoid : s(x,y)∉pa.edges := by
    intro he
    exact hyNotA (hpaS y (pa.snd_mem_support_of_mem_edges he))
  have hpbAvoid : s(x,y)∉pb.edges := by
    intro he
    exact hxNotB (hpbS x (pb.fst_mem_support_of_mem_edges he))
  let p : G.Walk y x := pb.append pa.reverse
  have hpLen : p.length≤12 := by
    simp only [p,Walk.length_append,Walk.length_reverse]
    omega
  have hpAvoid : s(x,y)∉p.edges := by
    simp only [p,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
    exact not_or.mpr ⟨hpbAvoid,hpaAvoid⟩
  have hpS : ∀ v∈p.support, v∈Set.range a ∨ v∈Set.range b := by
    intro v hv
    simp only [p,Walk.support_append,Walk.support_reverse,List.mem_append] at hv
    rcases hv with hv | hv
    · exact Or.inr (hpbS v hv)
    · exact Or.inl (hpaS v (List.mem_reverse.mp (List.mem_of_mem_tail hv)))
  obtain ⟨q,hq,hqLen,hqEdge,hqS⟩ :=
    ShortDetourCycle.cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
  obtain ⟨Q,hQRange⟩ := DodecagonSupport.exists_copy_of_cycle12 q hq hqLen
  have hxQ : x∈Set.range Q := by rw [hQRange]; exact q.start_mem_support
  have hyQ : y∈Set.range Q := by rw [hQRange]; exact q.snd_mem_support_of_mem_edges hqEdge
  have hQA : Set.range Q≠Set.range a := by intro he; exact hyNotA (he ▸ hyQ)
  have hQB : Set.range Q≠Set.range b := by intro he; exact hxNotB (he ▸ hxQ)
  obtain ⟨S,hS,hScover⟩ := intersection_cover_four hm hdeg hvt hmin hno5 Q a hQA
    (by obtain ⟨i,hi⟩ := hxQ; exact ⟨i,by rw [hi]; exact hx⟩)
  obtain ⟨T,hT,hTcover⟩ := intersection_cover_four hm hdeg hvt hmin hno5 Q b hQB
    (by obtain ⟨i,hi⟩ := hyQ; exact ⟨i,by rw [hi]; exact hy⟩)
  have hCover : ∀ z, z∈Set.range Q → z∈Set.range a ∨ z∈Set.range b := by
    intro z hz
    have hzS : z∈q.support := by rwa [hQRange] at hz
    have hh := hqS z hzS
    simp only [List.mem_cons] at hh
    rcases hh with hzEq | hzP
    · exact Or.inl (by simpa only [hzEq] using hx)
    · exact hpS z hzP
  have hSub : Finset.univ.image Q ⊆ S∪T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have hiQ : Q i∈Set.range Q := ⟨i,rfl⟩
    apply Finset.mem_union.mpr
    rcases hCover (Q i) hiQ with hiA | hiB
    · exact Or.inl (hScover _ hiQ hiA)
    · exact Or.inr (hTcover _ hiQ hiB)
  have hCard : (Finset.univ.image Q).card=12 := by
    change (Finset.univ.image Q.toHom).card=12
    rw [Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
  have hLe := Finset.card_le_card hSub
  have hUnion := Finset.card_union_le S T
  omega

#print axioms small_intersection_pattern
#print axioms cell_unique
#print axioms outer_disjoint
end ThetaThreeGeometry
