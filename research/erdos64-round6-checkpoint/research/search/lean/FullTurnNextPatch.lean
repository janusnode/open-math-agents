import FullTurnWitnessParser

/-! Checked positive next-patch embeddings. A finite label map constructs an
actual graph copy through the same active-label edge realization as rejecting
witnesses. No isomorphism quotient or vertex-surjectivity claim is used. -/

namespace FullTurnCertificate
open SimpleGraph Function

instance (es : List (ℕ × ℕ)) (z : ℕ) : Decidable (z ∈ Vertices es) := by
  unfold Vertices
  infer_instance

theorem edge_symm {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    Edge es v u := h.elim Or.inr Or.inl

def copyOfLabelMap {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G where
  toHom := {
    toFun := fun i => F (codes i)
    map_rel' := by
      intro i j hij
      exact edge_map F hadj (hedges i j hij)
  }
  injective' := by
    intro i j hij
    exact hinj (hF (hactive i) (hactive j) hij)

def EdgeRealization.copyOfLabelMap {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ}
    (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G :=
  FullTurnCertificate.copyOfLabelMap R.labels R.injective R.adjacent K codes hinj hactive hedges

def natEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u.val,v.val) ∈ es)

instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (natEdgeGraph n es).Adj := by
  unfold natEdgeGraph
  infer_instance

def NextMapValid (es : List (ℕ × ℕ)) (n : ℕ)
    (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) : Prop :=
  codes.length=n ∧ codes.Nodup ∧
    (∀ i : Fin n, codeAt codes i ∈ Vertices es) ∧
    (∀ e ∈ targetEdges, e.1<n ∧ e.2<n ∧
      Edge es (codes.getD e.1 0) (codes.getD e.2 0))

instance (es : List (ℕ × ℕ)) (n : ℕ) (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) :
    Decidable (NextMapValid es n targetEdges codes) := by
  unfold NextMapValid
  infer_instance

def nextPatchCopy {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} {targetEdges : List (ℕ × ℕ)} {codes : List ℕ}
    (h : NextMapValid es n targetEdges codes) : (natEdgeGraph n targetEdges).Copy G :=
  copyOfLabelMap F hF hadj (natEdgeGraph n targetEdges) (codeAt codes)
    (by
      intro i j hij
      have hi : i.val<codes.length := by simpa only [h.1] using i.isLt
      have hj : j.val<codes.length := by simpa only [h.1] using j.isLt
      exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij))
    h.2.2.1
    (by
      intro i j hij
      change i≠j ∧ ((i.val,j.val)∈targetEdges ∨ (j.val,i.val)∈targetEdges) at hij
      rcases hij.2 with he | he
      · exact (h.2.2.2 _ he).2.2
      · exact edge_symm (h.2.2.2 _ he).2.2)

#print axioms copyOfLabelMap
#print axioms nextPatchCopy
end FullTurnCertificate
