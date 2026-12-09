from pathlib import Path
HERE=Path(__file__).resolve().parent
src=(HERE.parent/'crowd/pr-228811-source.lean').read_text()
a=src.index('private lemma cycle12_no_chord');b=src.index('/-- Helper: if `x = c i`',a)
chord=src[a:b].replace('private ','')
s='''import K4ModelCertificates
/-!
Actual-graph four-way extension of the saturated theta3 K4. The four next
models remain unclosed. All contacts are handled by the first/last-hit
certificate engine; theta3 remains allowed. Credit in FirstLastModel.lean.
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast
set_option maxHeartbeats 3000000
'''+chord+'''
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
  · exact ⟨e,he,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inl ⟨h.2,h.1⟩⟩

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
  refine ⟨{ toHom := { toFun := φ, map_rel' := ?_ }, injective' := hinj }⟩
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
'''
# A shared template avoids opaque auto-generated proof terms while retaining
# separate explicit positive certificates for the two asymmetric branches.
for branch,nexta,other,flag in [(11,10,19,'false'),(19,18,11,'true')]:
 spec='k4Spec'+str(branch)
 s+=f'''
theorem k4_branch{branch}_transition {{V : Type}} [Fintype V] {{G : SimpleGraph V}}
    [DecidableRel G.Adj] (hG : GoodG G) (h5 : ¬ CleanTheta G 5)
    (f : k4StarGraph.Copy G) (K : (cycleGraph 12).Copy G)
    (h0 : K 0 = f {branch}) (h1 : K 1 = f 0) (h2 : K 2 = f 1) (h3 : K 3 = f 22) :
    cycleGraph 32 ⊑ G ∨ ∃ hit : Bool, Nonempty ((k4NextGraph {flag} hit).Copy G) := by
  have hOther : f {other} ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 1 (f {other})
    · rw [h1]; exact f.toHom.map_rel' (by decide)
    · change f {other} ≠ K 2
      rw [h2]
      exact fun h => (by decide : ({other} : Fin 23) ≠ 1) (f.injective h)
    · change f {other} ≠ K 0
      rw [h0]
      exact fun h => (by decide : ({other} : Fin 23) ≠ {branch}) (f.injective h)
  have hTwo : f 2 ∉ Set.range K := by
    apply cycle12_unused_neighbor_not_mem hG K 2 (f 2)
    · rw [h2]; exact f.toHom.map_rel' (by decide)
    · change f 2 ≠ K 3
      rw [h3]
      exact fun h => (by decide : (2 : Fin 23) ≠ 22) (f.injective h)
    · change f 2 ≠ K 1
      rw [h1]
      exact fun h => (by decide : (2 : Fin 23) ≠ 0) (f.injective h)
  have hNext : f {nexta} ∈ Set.range K → K 11 = f {nexta} := by
    intro hm
    apply cycle12_predecessor_of_neighbor hG K (f {nexta}) hm
    · rw [h0]; exact f.toHom.map_rel' (by decide)
    · rw [h1]
      exact fun h => (by decide : ({nexta} : Fin 23) ≠ 0) (f.injective h)
  apply resolve_model_transition hG Or.inl {spec} {spec}_checked
    (by simp [{spec}]) (by intro _; exact h5)
    f f.injective (k4Star_copy_edges f) K
    (fun _ => h0) (fun _ => h1) (fun _ => h2)
  · intro z hz _
    change z ∈ [{other},2] at hz
    simp only [List.mem_cons,List.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hOther
    · exact hTwo
  · exact (by decide : ∀ i : Fin 23,
      i.val = {branch} ∨ i.val = 0 ∨ i.val = 1 ∨ i.val = 22 ∨ i.val = {nexta} ∨
      i.val ∈ [{other},2] ∨ i.val ∈ {spec}.targets)
  · intro _ _; exact h3
  · intro _ hm; exact hNext hm
  · intro up un _ hup hun hfresh
    have hupTrue : up = true := hup.mpr (fun _ => ⟨3,h3.symm⟩)
    subst up
    cases un
    · change (∀ j : ℕ, 3 < j → j < 12 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : {branch} < 23)
        (by decide : 3 < 12) (by decide : 12 ≤ 12) h3 h0 hfresh
      right
      refine ⟨false,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj
    · have hmem : f {nexta} ∈ Set.range K := (hun.mp rfl) (by decide)
      change (∀ j : ℕ, 3 < j → j < 11 → K (j : Fin 12) ∉ Set.range f) at hfresh
      obtain ⟨ψ,hψinj,hψadj,_,_⟩ := extend_one_arc f.injective k4Star_edges_bounded
        (k4Star_copy_edges f) K (by decide : 22 < 23) (by decide : {nexta} < 23)
        (by decide : 3 < 11) (by decide : 11 ≤ 12) h3 (hNext hmem) hfresh
      right
      refine ⟨true,?_⟩
      exact copy_of_edge_embedding ψ hψinj hψadj
'''
s+='''
#print axioms k4_branch11_transition
#print axioms k4_branch19_transition
end ThetaThreeCore
'''
# Lean's nested structure fields use explicit multiline layout.
s=s.replace("  refine ⟨{ toHom := { toFun := φ, map_rel' := ?_ }, injective' := hinj }⟩",'''  refine ⟨{
    toHom := {
      toFun := φ
      map_rel' := ?_
    }
    injective' := hinj
  }⟩''')
(HERE/'K4FourTransition.lean').write_text(s)
print('transition wrapper bytes',len(s.encode()))
