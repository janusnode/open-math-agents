import OddNextPatch

/-! Active-label extension realization. The construction and its proof are
ported from checked Janus R8 PatchData/CertificateConsumer and use only the
new OddNatAdapter. No unused label is required to be injective or active. -/
namespace OddContact
open SimpleGraph Function
open Fin.NatCast

def cycleEdges12 (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun i => (labels i,labels (i+1)))

def extensionEdges (es : List (ℕ × ℕ)) (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  es ++ cycleEdges12 labels

theorem actual_extension_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e ∈ oldEdges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ R : EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G,
      (∀ u : Fin n, R.labels u.val = f u) ∧
      (∀ i : Fin 12, R.labels (cycleLabel contact i) = E i) := by
  obtain ⟨F,hF,hOld,hNew,hOldAdj,hNewAdj⟩ := nat_extension_realization f E hc
  have hend : ∀ u v, (u,v) ∈ extensionEdges oldEdges (cycleLabel contact) →
      u ∈ Set.range (@vertexLabel n contact) ∧ v ∈ Set.range (@vertexLabel n contact) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · have hh := hb (u,v) hold
      exact ⟨old_label_active ⟨u,hh.1⟩,old_label_active ⟨v,hh.2.1⟩⟩
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
      have hu := congrArg Prod.fst hi
      have hv := congrArg Prod.snd hi
      change cycleLabel contact i = u at hu
      change cycleLabel contact (i+1) = v at hv
      exact ⟨hu ▸ cycle_label_active contact i,hv ▸ cycle_label_active contact (i+1)⟩
  refine ⟨⟨F,hF.mono (vertices_subset_of_endpoints hend),?_⟩,hOld,hNew⟩
  intro u v huv
  rcases List.mem_append.mp huv with hold | hnew
  · have hh := hb (u,v) hold
    let a : Fin n := ⟨u,hh.1⟩
    let b : Fin n := ⟨v,hh.2.1⟩
    apply hOldAdj a b
    change a ≠ b ∧ ((a.val,b.val) ∈ oldEdges ∨ (b.val,a.val) ∈ oldEdges)
    refine ⟨?_,Or.inl hold⟩
    intro he
    exact hh.2.2 (congrArg Fin.val he)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
    have hu := congrArg Prod.fst hi
    have hv := congrArg Prod.snd hi
    change cycleLabel contact i = u at hu
    change cycleLabel contact (i+1) = v at hv
    rw [←hu,←hv]
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    exact hNewAdj i (i+1) (hstep i)

theorem extension_edge_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e ∈ oldEdges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    Nonempty (EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G) := by
  obtain ⟨R,_,_⟩ := actual_extension_realization oldEdges hb f E hc
  exact ⟨R⟩

#print axioms actual_extension_realization
#print axioms extension_edge_realization
end OddContact
