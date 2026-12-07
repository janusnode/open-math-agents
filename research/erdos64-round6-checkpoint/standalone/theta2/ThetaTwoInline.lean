import Mathlib

namespace ThetaTwoInline
open SimpleGraph Function
open Fin.NatCast

/- Theta2 rich data, with every auxiliary definition local to this proof. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma theta_two_rich_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y) ∧
    (∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D) := by
  classical
  let DT_reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
    if flip then i - j else i + j

  have DT_reindex_inj : ∀ i flip, Function.Injective (DT_reindex i flip) := by decide
  have DT_reindex_surj : ∀ i flip, Function.Surjective (DT_reindex i flip) := by decide
  have DT_reindex_adj : ∀ i flip j k,
      (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (DT_reindex i flip j) (DT_reindex i flip k) := by decide

  let DT_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := fun j => c (DT_reindex i flip j)
      map_rel' := fun {_ _} h => c.toHom.map_rel' (DT_reindex_adj i flip _ _ h)
    }
    injective' := c.injective.comp (DT_reindex_inj i flip)
  }

  have DT_range_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : Set.range (DT_reparam c i flip) = Set.range c := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨DT_reindex i flip j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := DT_reindex_surj i flip j
      exact ⟨k, congrArg c hk⟩


  let DT_CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
      (∀ i : Fin 12, i.val ≤ l → A i = B i)
  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have NF_forward_length (s : Fin 12) (d : Nat) : (NF_forward s d).length = d := by
    induction d with
    | zero => simp [NF_forward]
    | succ d ih => simp [NF_forward, ih]

  have NF_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have NF_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have NF_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases NF_short_direction i j with hf | hr
    · exact ⟨(NF_forward i (j - i).val).copy rfl (NF_arc_ends i j), by simpa [NF_forward_length] using hf⟩
    · exact ⟨((NF_forward j (i - j).val).copy rfl (NF_arc_ends j i)).reverse, by simpa [NF_forward_length] using hr⟩

  have NF_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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


  have NF_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := NF_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        NF_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  /- Finite incidence gives C12 two-path coverage from a clean theta2. -/

  let TC_TurnSupport {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ C : (cycleGraph 12).Copy G,
        v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

  have TC_range_comp_iso {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
      g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

  have TC_turnSupport_map {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) {v : V} (h : TC_TurnSupport G v) : TC_TurnSupport G (g v) := by
    intro x y hx hy hxy
    have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
    have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
    obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
      (fun he => hxy (g.symm.injective he))
    refine ⟨g.toCopy.comp C,(TC_range_comp_iso g C v).mpr hv,?_,?_⟩
    · simpa using (TC_range_comp_iso g C (g.symm x)).mpr hu
    · simpa using (TC_range_comp_iso g C (g.symm y)).mpr hw

  /- Align a shortest-cycle support along an actual ordered two-edge path. -/
  have TC_align_two_path {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {x v y : V}
      (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
      (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
        Set.range D = Set.range C := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by simpa [hi,hj] using hxv.symm)
    have hik : (cycleGraph 12).Adj i k := (NF_copy_adj_iff hmin C i k).mp
      (by simpa [hi,hk] using hvy)
    have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
    have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
        (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
        DT_reindex j flip 0=j ∧ DT_reindex j flip 1=i ∧
        DT_reindex j flip 2=k := by decide
    obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
    refine ⟨DT_reparam C j flip,?_,?_,?_,DT_range_reparam C j flip⟩
    · change C (DT_reindex j flip 0)=x; rw [h0,hj]
    · change C (DT_reindex j flip 1)=v; rw [h1,hi]
    · change C (DT_reindex j flip 2)=y; rw [h2,hk]

  let TC_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) : Finset ((cycleGraph 12).Copy G) := by
    classical
    exact Finset.univ.filter (fun C => v ∈ Set.range C)

  have TC_mem_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) (C : (cycleGraph 12).Copy G) : C∈TC_copiesAt G v ↔ v∈Set.range C := by
    classical
    simp [TC_copiesAt]

  let TC_copyEquiv {V : Type} {G : SimpleGraph V} (g : G ≃g G) :
      (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G := {
    toFun C := g.toCopy.comp C
    invFun C := g.symm.toCopy.comp C
    left_inv C := by ext i; exact g.symm_apply_apply (C i)
    right_inv C := by ext i; exact g.apply_symm_apply (C i)
  }

  /- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
  have TC_copiesAt_card_eq {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
      (TC_copiesAt G v).card = (TC_copiesAt G w).card := by
    classical
    obtain ⟨g,hg⟩ := hvt v w
    have heq : (TC_copiesAt G v).map (TC_copyEquiv g).toEmbedding = TC_copiesAt G w := by
      ext C
      simp only [Finset.mem_map_equiv, TC_mem_copiesAt]
      change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
      rw [← hg]
      simpa using (TC_range_comp_iso g.symm C (g v))
    rw [← heq,Finset.card_map]

  /- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
  have TC_incidence_reverse {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
      (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
      ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
    classical
    have hsub : TC_copiesAt G v ⊆ TC_copiesAt G w := by
      intro C hC
      exact (TC_mem_copiesAt G w C).mpr (h C ((TC_mem_copiesAt G v C).mp hC))
    have heq := Finset.eq_of_subset_of_card_le hsub (TC_copiesAt_card_eq hvt v w).ge
    intro C hC
    exact (TC_mem_copiesAt G v C).mp (heq ▸ (TC_mem_copiesAt G w C).mpr hC)

  have TC_neighborFinset_of_three {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
      (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
      (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
      G.neighborFinset v = {p,q,r} := by
    classical
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hp
      · exact (G.mem_neighborFinset _ _).mpr hq
      · exact (G.mem_neighborFinset _ _).mpr hr
    · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
      rw [hc]
      exact (hdeg v).le

  have TC_turnSupport_of_three_pairs {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
      TC_TurnSupport G v := by
    classical
    intro x y hx hy hxy
    have hx' : x=p ∨ x=q ∨ x=r := by
      have hh := (G.mem_neighborFinset v x).mpr hx
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hy' : y=p ∨ y=q ∨ y=r := by
      have hh := (G.mem_neighborFinset v y).mpr hy
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hpq
    · exact hpr
    · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
    · exact False.elim (hxy rfl)
    · exact hqr
    · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
    · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
    · exact False.elim (hxy rfl)

  have TC_common_neighbor_of_missing_turn {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hn : ¬ TC_TurnSupport G v) :
      ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
    classical
    intro C hCv
    by_contra hp
    obtain ⟨i,hi⟩ := hCv
    have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
      have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
    have hnext := hneighbor (i+1) (hstep i)
    have hprev := hneighbor (i+11) (hback i)
    have hne : C (i+1)≠C (i+11) := by
      intro he
      have h : ∀ i : Fin 12, i+1≠i+11 := by decide
      exact h i (C.injective he)
    have hqr : q∈Set.range C ∧ r∈Set.range C := by
      rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
      all_goals first
        | exact False.elim (hp ⟨i+1,hnp⟩)
        | exact False.elim (hp ⟨i+11,hpp⟩)
        | exact False.elim (hne (hnq.trans hpq.symm))
        | exact False.elim (hne (hnr.trans hpr.symm))
        | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
        | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
    exact hn (TC_turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)

  /- A clean theta2 gives all neighbor-pair types everywhere. -/
  have TC_turnSupport_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, TC_TurnSupport G v := by
    classical
    obtain ⟨A,B,hmem,heq⟩ := htheta
    intro z
    by_contra hz
    have hbad (v : V) : ¬ TC_TurnSupport G v := by
      intro hv
      obtain ⟨g,hg⟩ := hvt v z
      exact hz (by simpa only [hg] using TC_turnSupport_map g hv)
    have hN0 : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
      · intro h
        have hi := (hmem 11).mp ⟨11,h.symm⟩
        omega
    have hN2 : G.neighborFinset (A 2)={A 1,A 3,B 3} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 2 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠3) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠3) (B.injective h)
      · intro h
        have hi := (hmem 3).mp ⟨3,h.symm⟩
        omega
    have hf0 : ∀ C : (cycleGraph 12).Copy G,
        A 0∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN0
        ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
        ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩
        (hbad (A 0))
    have hf2 : ∀ C : (cycleGraph 12).Copy G,
        A 2∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN2
        ⟨A,⟨2,rfl⟩,⟨1,rfl⟩,⟨3,rfl⟩⟩
        ⟨B,⟨2,(heq 2 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨3,rfl⟩⟩
        (hbad (A 2))
    have hr0 := TC_incidence_reverse hvt hf0
    have hr2 := TC_incidence_reverse hvt hf2
    have hcommon (y : V) (hy : G.Adj (A 0) y)
        (hAy : y∈Set.range A) (hBy : y∈Set.range B) : y=A 1 := by
      obtain ⟨i,hi⟩ := hAy
      have hi2 : i.val≤2 := (hmem i).mp (by rw [hi]; exact hBy)
      have hadj : (cycleGraph 12).Adj 0 i := (NF_copy_adj_iff hmin A 0 i).mp
        (by simpa [hi] using hy)
      have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 0 i → i.val≤2 → i=1 := by decide
      exact hi.symm.trans (congrArg A (hfinite i hadj hi2))
    obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
    have hpre (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) :
        A 1∈Set.range (g.symm.toCopy.comp C) := by
      have hh := (TC_range_comp_iso g.symm C (A 0)).mpr hC
      simpa only [← hg,g.symm_apply_apply] using hh
    have htransport (x : V)
        (hx : ∀ C : (cycleGraph 12).Copy G, A 1∈Set.range C → x∈Set.range C)
        (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) : g x∈Set.range C := by
      obtain ⟨i,hi⟩ := hx (g.symm.toCopy.comp C) (hpre C hC)
      exact ⟨i,by simpa using congrArg g hi⟩
    have hG0 : G.Adj (A 0) (g (A 0)) := by
      have hh : G.Adj (g (A 1)) (g (A 0)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 0))
      simpa only [hg] using hh
    have hG2 : G.Adj (A 0) (g (A 2)) := by
      have hh : G.Adj (g (A 1)) (g (A 2)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 2))
      simpa only [hg] using hh
    have hzero : g (A 0)=A 1 := hcommon _ hG0
      (htransport _ hr0 A ⟨0,rfl⟩)
      (htransport _ hr0 B ⟨0,(heq 0 (by decide)).symm⟩)
    have htwo : g (A 2)=A 1 := hcommon _ hG2
      (htransport _ hr2 A ⟨0,rfl⟩)
      (htransport _ hr2 B ⟨0,(heq 0 (by decide)).symm⟩)
    exact (by decide : (0 : Fin 12)≠2) (A.injective (g.injective (hzero.trans htwo.symm)))

  /- Every ordered nonbacktracking two-edge path lies on a C12. -/
  have TC_all_two_paths_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
        ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y := by
    intro x v y hxv hvy hxy
    obtain ⟨C,hv,hx,hy⟩ := TC_turnSupport_of_clean_theta_two G hdeg hvt hmin htheta v
      x y hxv.symm hvy hxy
    obtain ⟨D,h0,h1,h2,_⟩ := TC_align_two_path hmin C hxv hvy hxy hx hv hy
    exact ⟨D,h0,h1,h2⟩

  /- Four distinct C12 supports at every vertex follow from theta2 coverage. -/

  have TC_third_neighbor_not_mem {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {w : V}
      (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) : w∉Set.range C := by
    rintro ⟨i,hi⟩
    have hadj : (cycleGraph 12).Adj 1 i := (NF_copy_adj_iff hmin C 1 i).mp
      (by simpa [hi] using hw)
    have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
    rcases hfinite i hadj with rfl | rfl
    · exact h0 hi.symm
    · exact h2 hi.symm

  have TC_support_ne_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
      Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
    intro he
    apply hne
    ext x
    constructor
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp C) := ⟨i,congrArg g hi⟩
      rw [he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp D) := ⟨i,congrArg g hi⟩
      rw [← he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩

  /- There are at least four distinct C12 vertex supports through every vertex. -/
  have TC_four_supports_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
        v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
        Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
        Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D := by
    classical
    have hcover := TC_all_two_paths_of_clean_theta_two G hdeg hvt hmin htheta
    obtain ⟨A,B,hmem,heq⟩ := htheta
    have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
    have hex : ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
      by_contra hn
      have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
        intro w hw
        have hw' : w=A 0 ∨ w=A 2 := by
          by_contra h
          have hh := not_or.mp h
          exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
      have hle := Finset.card_le_card hsub
      have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
      have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
      omega
    obtain ⟨w,hw,hw0,hw2⟩ := hex
    have hwA : w∉Set.range A := TC_third_neighbor_not_mem hmin A hw hw0 hw2
    have hwB : w∉Set.range B := TC_third_neighbor_not_mem hmin B
      (by rw [← heq 1 (by decide)]; exact hw)
      (by rw [← heq 0 (by decide)]; exact hw0)
      (by rw [← heq 2 (by decide)]; exact hw2)
    obtain ⟨C,hC0,hC1,hC2⟩ := hcover (A 0) (A 1) w (A.toHom.map_rel' (by decide)) hw hw0.symm
    obtain ⟨D,hD0,hD1,hD2⟩ := hcover (A 2) (A 1) w (A.toHom.map_rel' (by decide)) hw hw2.symm
    have h0D : A 0∉Set.range D := TC_third_neighbor_not_mem hmin D
      (by rw [hD1]; exact A.toHom.map_rel' (by decide))
      (by rw [hD0]; exact h02)
      (by rw [hD2]; exact hw0.symm)
    have hAB : Set.range A≠Set.range B := by
      intro he
      have hh : A 11∈Set.range B := he ▸ (show A 11∈Set.range A from ⟨11,rfl⟩)
      have hh' := (hmem 11).mp hh
      omega
    have hAC : Set.range A≠Set.range C := by intro he; exact hwA (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hAD : Set.range A≠Set.range D := by intro he; exact hwA (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hBC : Set.range B≠Set.range C := by intro he; exact hwB (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hBD : Set.range B≠Set.range D := by intro he; exact hwB (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hCD : Set.range C≠Set.range D := by
      intro he
      exact h0D (he ▸ (show A 0∈Set.range C from ⟨0,hC0⟩))
    intro v
    obtain ⟨g,hg⟩ := hvt (A 1) v
    refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,g.toCopy.comp D,
      ⟨1,hg⟩,⟨1,?_⟩,⟨1,?_⟩,⟨1,?_⟩,
      TC_support_ne_map g A B hAB,TC_support_ne_map g A C hAC,TC_support_ne_map g A D hAD,
      TC_support_ne_map g B C hBC,TC_support_ne_map g B D hBD,TC_support_ne_map g C D hCD⟩
    · change g (B 1)=v
      rw [← heq 1 (by decide),hg]
    · change g (C 1)=v
      rw [hC1,hg]
    · change g (D 1)=v
      rw [hD1,hg]
  have girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)
  exact ⟨TC_all_two_paths_of_clean_theta_two G hdeg hvt girth htheta,
    TC_four_supports_of_clean_theta_two G hdeg hvt girth htheta⟩

#print axioms theta_two_rich_data
end ThetaTwoInline
