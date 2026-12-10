import FirstLastModel
/-!
A checked degree-two extension for the saturated theta3 K4 subdivision.
The labels0..19 are the two C12 seed cycles, and the added6–20–21–17
path closes the K4 with arm lengths(3,6,3,3,6,3).
The short-path certificates below are generated data, checked by the kernel.
The short-path interpretation comes from the independently checked
Cameron-Lyons toolkit (credit and exact source hash in FirstLastModel.lean).
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast
set_option maxHeartbeats 2000000

def k4Edges : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(6,20),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(17,21),(18,19),(20,21)]

def k4Graph : SimpleGraph (Fin 22) where
  Adj u v := hasEdge k4Edges u.val v.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel k4Graph.Adj := by
  unfold k4Graph
  infer_instance

def k4PathFromOne : Fin 22 → List ℕ := ![[1,0],[1],[1,2],[1,2,3],[1,2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[1,0,11,10,9,8,7],[1,0,11,10,9,8],[1,0,11,10,9],[1,0,11,10],[1,0,11],[1,2,3,12],[1,2,3,12,13],[1,2,3,12,13,14],[1,0,19,18,17,16,15],[1,0,19,18,17,16],[1,0,19,18,17],[1,0,19,18],[1,0,19],[1,0,19,18,17,21,20],[1,0,19,18,17,21]]

theorem k4PathFromOne_checked : ∀ i : Fin 22,
    checkPath k4Edges 22 1 i.val (k4PathFromOne i) = true ∧
    (k4PathFromOne i).length ≤ 11 ∧
    (i ≠ 0 → i ≠ 2 → (k4PathFromOne i).length ≠ 2) := by
  decide

lemma hasEdge_of_mem {edges : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ edges) :
    hasEdge edges e.1 e.2 = true := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma k4_copy_edges {V : Type} {G : SimpleGraph V} (f : k4Graph.Copy G) :
    ∀ e ∈ k4Edges, ∀ (hu : e.1 < 22) (hv : e.2 < 22),
      G.Adj (f ⟨e.1, hu⟩) (f ⟨e.2, hv⟩) := by
  intro e he hu hv
  apply f.toHom.map_rel'
  exact hasEdge_of_mem he

/-- At the old degree-two vertex1, every ambient third neighbor is outside
this entire22-vertex K4 copy, even when the copy was not assumed induced. -/
theorem k4_third_neighbor_fresh {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (f : k4Graph.Copy G) {w : V}
    (hw : G.Adj (f 1) w) (hw0 : w ≠ f 0) (hw2 : w ≠ f 2) :
    w ∉ Set.range f := by
  rintro ⟨i, hi⟩
  have h0 : i ≠ 0 := by intro he; subst i; exact hw0 hi.symm
  have h2 : i ≠ 2 := by intro he; subst i; exact hw2 hi.symm
  obtain ⟨hp, hlen, hnot⟩ := k4PathFromOne_checked i
  obtain ⟨p, hpath, hlength, _, _⟩ :=
    walk_of_checkPath f.injective (k4_copy_edges f) (by decide : 1 < 22) i.isLt hp
  have hAdj : G.Adj (f 1) (f i) := by rw [hi]; exact hw
  let q : G.Walk (f 1) (f i) := hAdj.toWalk
  have heq := hG.eq_of_isPath_add_le_11 p q hpath (by simp [q,hAdj.ne]) (by
    simp only [q, Adj.length_toWalk, hlength]
    omega)
  have hL := congrArg Walk.length heq
  simp only [q, Adj.length_toWalk, hlength] at hL
  have hh := hnot h0 h2
  omega

/-- Elementary degree-three neighbor selection. The corresponding complete
neighbor-set helper is indexed on the shared wiki as declaration946662. -/
lemma third_neighbor_of_degree_three {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (v a b : V) (hab : a ≠ b) :
    ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  classical
  by_contra hn
  have hsub : G.neighborFinset v ⊆ ({a,b} : Finset V) := by
    intro w hw
    have hcases : w=a ∨ w=b := by
      by_contra h
      have hh := not_or.mp h
      exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hcases
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset v).card = 3 := hdeg v
  have hd : ({a,b} : Finset V).card = 2 := by simp [hab]
  omega

def k4StarEdges : List (ℕ × ℕ) := k4Edges ++ [(1,22)]

def k4StarGraph : SimpleGraph (Fin 23) where
  Adj u v := hasEdge k4StarEdges u.val v.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel k4StarGraph.Adj := by
  unfold k4StarGraph
  infer_instance

def k4Lift (i : Fin 22) : Fin 23 := ⟨i.val,by omega⟩
def k4StarRealize {V : Type} {G : SimpleGraph V} (f : k4Graph.Copy G)
    (w : V) (i : Fin 23) : V := if h : i.val < 22 then f ⟨i.val,h⟩ else w

theorem k4StarRealize_old {V : Type} {G : SimpleGraph V}
    (f : k4Graph.Copy G) (w : V) (i : Fin 22) :
    k4StarRealize f w (k4Lift i) = f i := by
  simp [k4StarRealize,k4Lift,i.isLt]

theorem k4StarRealize_new {V : Type} {G : SimpleGraph V}
    (f : k4Graph.Copy G) (w : V) : k4StarRealize f w 22 = w := by
  simp [k4StarRealize]

theorem k4StarRealize_injective {V : Type} {G : SimpleGraph V}
    (f : k4Graph.Copy G) (w : V) (hw : w ∉ Set.range f) :
    Injective (k4StarRealize f w) := by
  intro i j hij
  by_cases hi : i.val < 22 <;> by_cases hj : j.val < 22
  · have hh : (⟨i.val,hi⟩ : Fin 22) = ⟨j.val,hj⟩ :=
      f.injective (by simpa [k4StarRealize,hi,hj] using hij)
    exact Fin.ext (congrArg (fun x : Fin 22 => x.val) hh)
  · have hh : f ⟨i.val,hi⟩ = w := by simpa [k4StarRealize,hi,hj] using hij
    exact False.elim (hw ⟨⟨i.val,hi⟩,hh⟩)
  · have hh : w = f ⟨j.val,hj⟩ := by simpa [k4StarRealize,hi,hj] using hij
    exact False.elim (hw ⟨⟨j.val,hj⟩,hh.symm⟩)
  · apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega

theorem k4StarGraph_adj_cases : ∀ u v : Fin 23, k4StarGraph.Adj u v →
    (u.val < 22 ∧ v.val < 22 ∧ hasEdge k4Edges u.val v.val = true) ∨
    (u = 1 ∧ v = 22) ∨ (u = 22 ∧ v = 1) := by
  decide

/-- An actual K4 copy in the ambient cubic graph extends to the23-vertex
model by its required third neighbor at1. No freshness premise is added. -/
theorem k4_extend_third_neighbor {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (f : k4Graph.Copy G) :
    ∃ F : k4StarGraph.Copy G, ∀ i : Fin 22, F (k4Lift i) = f i := by
  classical
  obtain ⟨w,hw,hw0,hw2⟩ := third_neighbor_of_degree_three hG.hdeg (f 1) (f 0) (f 2)
    (fun h => (by decide : (0 : Fin 22) ≠ 2) (f.injective h))
  have hfresh := k4_third_neighbor_fresh hG f hw hw0 hw2
  refine ⟨{
    toHom := {
      toFun := k4StarRealize f w
      map_rel' := ?_
    }
    injective' := k4StarRealize_injective f w hfresh
  },?_⟩
  · intro u v huv
    rcases k4StarGraph_adj_cases u v huv with ⟨hu,hv,he⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [k4StarRealize,dif_pos hu,dif_pos hv]
      exact f.toHom.map_rel' he
    · simpa [k4StarRealize] using hw
    · simpa [k4StarRealize] using hw.symm
  · intro i
    exact k4StarRealize_old f w i

def FullTurns {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
    ∃ E : (cycleGraph 12).Copy G, E 0 = x ∧ E 1 = v ∧ E 2 = y

/-- A faithful ambient extension: use the newly forced third neighbor,
then obtain an actual C12 on0–1–22 from full ordered-turn coverage. -/
theorem k4_extend_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (hturn : FullTurns G) (f : k4Graph.Copy G) :
    ∃ F : k4StarGraph.Copy G, ∃ E : (cycleGraph 12).Copy G,
      (∀ i : Fin 22, F (k4Lift i) = f i) ∧
      E 0 = F 0 ∧ E 1 = F 1 ∧ E 2 = F 22 := by
  obtain ⟨F,hF⟩ := k4_extend_third_neighbor hG f
  obtain ⟨E,h0,h1,h2⟩ := hturn (F 0) (F 1) (F 22)
    (F.toHom.map_rel' (by decide)) (F.toHom.map_rel' (by decide))
    (fun h => (by decide : (0 : Fin 23) ≠ 22) (F.injective h))
  exact ⟨F,E,hF,h0,h1,h2⟩

#print axioms k4_third_neighbor_fresh
#print axioms k4_extend_third_neighbor
#print axioms k4_extend_cycle
end ThetaThreeCore
