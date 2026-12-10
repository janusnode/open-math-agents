import K4ModelCertificates
/-!
Actual-graph four-way extension of the saturated theta3 K4. The four next
models remain unclosed. All contacts are handled by the first/last-hit
certificate engine; theta3 remains allowed. Credit in FirstLastModel.lean.
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast
set_option maxHeartbeats 3000000
section Chord
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma cycle12_no_chord (hG : GoodG G) (c : (cycleGraph 12).Copy G) {i j : Fin 12}
    (hadj : G.Adj (c i) (c j)) : j = i + 1 ∨ j = i - 1 := by
  obtain ⟨p, hp_path, hp_len, hp_le6, _⟩ := short_arc_walk c i j
  let e : G.Walk (c i) (c j) := Walk.cons hadj Walk.nil
  have he_path : e.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simpa using G.ne_of_adj hadj⟩
  have heq := hG.eq_of_isPath_add_le_11 e p he_path hp_path (by simp [e]; omega)
  have hlen1 : p.length = 1 := by
    have := congrArg Walk.length heq
    simpa [e] using this.symm
  rw [hp_len] at hlen1
  exact (by decide : ∀ i j : Fin 12, min (j - i).val (i - j).val = 1 → j = i + 1 ∨ j = i - 1) i j hlen1


end Chord

lemma cycle12_unused_neighbor_not_mem {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (K : (cycleGraph 12).Copy G)
    (i : Fin 12) (w : V) (hadj : G.Adj (K i) w)
    (hnext : w ≠ K (i+1)) (hprev : w ≠ K (i-1)) : w ∉ Set.range K := by
  rintro ⟨j,hj⟩
  have ha : G.Adj (K i) (K j) := by rw [hj]; exact hadj
  rcases cycle12_no_chord hG K ha with h | h
  · exact hnext (hj.symm.trans (congrArg K h))
  · exact hprev (hj.symm.trans (congrArg K h))

lemma cycle12_predecessor_of_neighbor {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (K : (cycleGraph 12).Copy G)
    (w : V) (hm : w ∈ Set.range K) (hadj : G.Adj (K 0) w) (hne : w ≠ K 1) :
    K 11 = w := by
  obtain ⟨j,hj⟩ := hm
  have ha : G.Adj (K 0) (K j) := by rw [hj]; exact hadj
  rcases cycle12_no_chord hG K ha with h | h
  · have : w = K 1 := by rw [←hj,h]; rfl
    exact False.elim (hne this)
  · have : K j = K 11 := by rw [h]; rfl
    exact this.symm.trans hj

lemma hasEdge_symm {edges : List (ℕ × ℕ)} {u v : ℕ}
    (h : hasEdge edges u v = true) : hasEdge edges v u = true := by
  simp only [hasEdge,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h ⊢
  obtain ⟨e,he,h | h⟩ := h
  · exact ⟨e,he,Or.inr h⟩
  · exact ⟨e,he,Or.inl h⟩

def edgeGraph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ hasEdge edges u.val v.val = true
  symm := ⟨by intro u v h; exact ⟨h.1.symm,hasEdge_symm h.2⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance (n : ℕ) (edges : List (ℕ × ℕ)) : DecidableRel (edgeGraph n edges).Adj := by
  unfold edgeGraph
  infer_instance

lemma copy_of_edge_embedding {V : Type} {G : SimpleGraph V} {n : ℕ}
    {edges : List (ℕ × ℕ)} (φ : Fin n → V) (hinj : Injective φ)
    (hadj : ∀ e ∈ edges, ∀ (hu : e.1 < n) (hv : e.2 < n),
      G.Adj (φ ⟨e.1,hu⟩) (φ ⟨e.2,hv⟩)) : Nonempty ((edgeGraph n edges).Copy G) := by
  refine ⟨{
    toHom := {
      toFun := φ
      map_rel' := ?_
    }
    injective' := hinj
  }⟩
  intro u v h
  exact adj_of_hasEdge hadj u.isLt v.isLt h.2

def k4NextSize (hit : Bool) : ℕ := if hit then 30 else 31

def k4NextEdges (branch hit : Bool) : List (ℕ × ℕ) :=
  addArcEdges k4StarEdges 23 22
    (if hit then (if branch then 18 else 10) else (if branch then 19 else 11))
    (if hit then 8 else 9)

def k4NextGraph (branch hit : Bool) : SimpleGraph (Fin (k4NextSize hit)) :=
  edgeGraph (k4NextSize hit) (k4NextEdges branch hit)

lemma k4Star_copy_edges {V : Type} {G : SimpleGraph V} (f : k4StarGraph.Copy G) :
    ∀ e ∈ k4StarEdges, ∀ (hu : e.1 < 23) (hv : e.2 < 23),
      G.Adj (f ⟨e.1,hu⟩) (f ⟨e.2,hv⟩) := by
  intro e he hu hv
  apply f.toHom.map_rel'
  exact hasEdge_of_mem he

lemma k4Star_edges_bounded : ∀ e ∈ k4StarEdges, e.1 < 23 ∧ e.2 < 23 := by
  decide

theorem k4_branch11_transition {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (h5 : ¬ CleanTheta G 5)
    (f : k4StarGraph.Copy G) (K : (cycleGraph 12).Copy G)
    (h0 : K 0 = f 11) (h1 : K 1 = f 0) (h2 : K 2 = f 1) (h3 : K 3 = f 22) :
    cycleGraph 32 ⊑ G ∨ ∃ hit : Bool, Nonempty ((k4NextGraph false hit).Copy G) := by
  have hOther : f 19 ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 1 (f 19)
    · rw [h1]; exact f.toHom.map_rel' (by decide)
    · change f 19 ≠ K 2
      rw [h2]
      exact fun h => (by decide : (19 : Fin 23) ≠ 1) (f.injective h)
    · change f 19 ≠ K 0
      rw [h0]
      exact fun h => (by decide : (19 : Fin 23) ≠ 11) (f.injective h)
  have hTwo : f 2 ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 2 (f 2)
    · rw [h2]; exact f.toHom.map_rel' (by decide)
    · change f 2 ≠ K 3
      rw [h3]
      exact fun h => (by decide : (2 : Fin 23) ≠ 22) (f.injective h)
    · change f 2 ≠ K 1
      rw [h1]
      exact fun h => (by decide : (2 : Fin 23) ≠ 0) (f.injective h)
  have hNext : f 10 ∈ Set.range K → K 11 = f 10 := by
    intro hm
    apply cycle12_predecessor_of_neighbor hG K (f 10) hm
    · rw [h0]; exact f.toHom.map_rel' (by decide)
    · rw [h1]
      exact fun h => (by decide : (10 : Fin 23) ≠ 0) (f.injective h)
  apply resolve_model_transition hG Or.inl k4Spec11 k4Spec11_checked
    (by simp [k4Spec11]) (by intro _; exact h5)
    f f.injective (k4Star_copy_edges f) K
    (fun _ => h0) (fun _ => h1) (fun _ => h2)
  · intro z hz _
    change z ∈ [19,2] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact hOther
    · exact hTwo
  · exact (by decide : ∀ i : Fin 23,
      i.val = 11 ∨ i.val = 0 ∨ i.val = 1 ∨ i.val = 22 ∨ i.val = 10 ∨
      i.val ∈ [19,2] ∨ i.val ∈ k4Spec11.targets)
  · intro _ _; exact h3
  · intro _ hm; exact hNext hm
  · intro up un _ hup hun hfresh
    have hupTrue : up = true := hup.mpr (fun _ => ⟨3,h3⟩)
    subst up
    cases un
    · change (∀ j : ℕ, 3 < j → j < 12 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : 11 < 23)
        (by decide : 3 < 12) (by decide : 12 ≤ 12) h3 h0 hfresh
      right
      refine ⟨false,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj
    · have hmem : f 10 ∈ Set.range K := (hun.mp rfl) (by decide)
      change (∀ j : ℕ, 3 < j → j < 11 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : 10 < 23)
        (by decide : 3 < 11) (by decide : 11 ≤ 12) h3 (hNext hmem) hfresh
      right
      refine ⟨true,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj

theorem k4_branch19_transition {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (h5 : ¬ CleanTheta G 5)
    (f : k4StarGraph.Copy G) (K : (cycleGraph 12).Copy G)
    (h0 : K 0 = f 19) (h1 : K 1 = f 0) (h2 : K 2 = f 1) (h3 : K 3 = f 22) :
    cycleGraph 32 ⊑ G ∨ ∃ hit : Bool, Nonempty ((k4NextGraph true hit).Copy G) := by
  have hOther : f 11 ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 1 (f 11)
    · rw [h1]; exact f.toHom.map_rel' (by decide)
    · change f 11 ≠ K 2
      rw [h2]
      exact fun h => (by decide : (11 : Fin 23) ≠ 1) (f.injective h)
    · change f 11 ≠ K 0
      rw [h0]
      exact fun h => (by decide : (11 : Fin 23) ≠ 19) (f.injective h)
  have hTwo : f 2 ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 2 (f 2)
    · rw [h2]; exact f.toHom.map_rel' (by decide)
    · change f 2 ≠ K 3
      rw [h3]
      exact fun h => (by decide : (2 : Fin 23) ≠ 22) (f.injective h)
    · change f 2 ≠ K 1
      rw [h1]
      exact fun h => (by decide : (2 : Fin 23) ≠ 0) (f.injective h)
  have hNext : f 18 ∈ Set.range K → K 11 = f 18 := by
    intro hm
    apply cycle12_predecessor_of_neighbor hG K (f 18) hm
    · rw [h0]; exact f.toHom.map_rel' (by decide)
    · rw [h1]
      exact fun h => (by decide : (18 : Fin 23) ≠ 0) (f.injective h)
  apply resolve_model_transition hG Or.inl k4Spec19 k4Spec19_checked
    (by simp [k4Spec19]) (by intro _; exact h5)
    f f.injective (k4Star_copy_edges f) K
    (fun _ => h0) (fun _ => h1) (fun _ => h2)
  · intro z hz _
    change z ∈ [11,2] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact hOther
    · exact hTwo
  · exact (by decide : ∀ i : Fin 23,
      i.val = 19 ∨ i.val = 0 ∨ i.val = 1 ∨ i.val = 22 ∨ i.val = 18 ∨
      i.val ∈ [11,2] ∨ i.val ∈ k4Spec19.targets)
  · intro _ _; exact h3
  · intro _ hm; exact hNext hm
  · intro up un _ hup hun hfresh
    have hupTrue : up = true := hup.mpr (fun _ => ⟨3,h3⟩)
    subst up
    cases un
    · change (∀ j : ℕ, 3 < j → j < 12 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : 19 < 23)
        (by decide : 3 < 12) (by decide : 12 ≤ 12) h3 h0 hfresh
      right
      refine ⟨false,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj
    · have hmem : f 18 ∈ Set.range K := (hun.mp rfl) (by decide)
      change (∀ j : ℕ, 3 < j → j < 11 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : 18 < 23)
        (by decide : 3 < 11) (by decide : 11 ≤ 12) h3 (hNext hmem) hfresh
      right
      refine ⟨true,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj

#print axioms k4_branch11_transition
#print axioms k4_branch19_transition
end ThetaThreeCore
