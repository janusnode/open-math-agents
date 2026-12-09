import OddNatAdapter
/-! Janus R8 witness port; no R8 bundled geometry or theta-exclusion context. -/

/- Source: OddWitnesses.lean -/
/- Ported from checked Janus round8 witness semantics. Only namespace/imports
and the raw clean-theta type spelling differ; no theta exclusion is assumed. -/
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i=j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j=i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj
end OddContact

/- Source: OddWitnessSemantics.lean -/
/- Ported from checked Janus round8 witness semantics. Only namespace/imports
and the raw clean-theta type spelling differ; no theta exclusion is assumed. -/
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
def Vertices (es : List (ℕ × ℕ)) : Set ℕ :=
  {z | ∃ e ∈ es, z = e.1 ∨ z = e.2}
theorem vertices_subset_of_endpoints {es : List (ℕ × ℕ)} {active : Set ℕ}
    (h : ∀ u v, (u,v) ∈ es → u ∈ active ∧ v ∈ active) :
    Vertices es ⊆ active := by
  rintro z ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv⟩ := h u v he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv
def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u,v) ∈ es ∨ (v,u) ∈ es
instance (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (Edge es u v) := by
  unfold Edge
  infer_instance
theorem edge_left_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    u ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inl rfl⟩
  · exact ⟨(v,u),h,Or.inr rfl⟩
theorem edge_right_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    v ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inr rfl⟩
  · exact ⟨(v,u),h,Or.inl rfl⟩
structure EdgeRealization {V : Type*} (es : List (ℕ × ℕ)) (G : SimpleGraph V) where
  labels : ℕ → V
  injective : Set.InjOn labels (Vertices es)
  adjacent : ∀ u v, (u,v) ∈ es → G.Adj (labels u) (labels v)
variable {es : List (ℕ × ℕ)} {V : Type*} {G : SimpleGraph V}
  (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
  (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
include hadj in
theorem edge_map {u v : ℕ} (h : Edge es u v) : G.Adj (F u) (F v) := by
  rcases h with h | h
  · exact hadj u v h
  · exact (hadj v u h).symm
def codeAt (c : List ℕ) {n : ℕ} (i : Fin n) : ℕ := c.getD i.val 0
def CycleValid (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) : Prop :=
  c.length = n+3 ∧ c.Nodup ∧
    ∀ i : Fin (n+3), Edge es (codeAt c i) (codeAt c (i+1))
instance (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) :
    Decidable (CycleValid es n c) := by
  unfold CycleValid
  infer_instance
theorem cycle_code_mem {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (i : Fin (n+3)) : codeAt c i ∈ Vertices es :=
  edge_left_mem (h.2.2 i)
theorem cycle_code_injective {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    Injective (codeAt c : Fin (n+3) → ℕ) := by
  intro i j hij
  have hi : i.val < c.length := by simpa only [h.1] using i.isLt
  have hj : j.val < c.length := by simpa only [h.1] using j.isLt
  exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij)
def cycleCopy {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    (cycleGraph (n+3)).Copy G :=
  copyOfNext G (fun i => F (codeAt c i))
    (by
      intro i j hij
      apply cycle_code_injective h
      exact hF (cycle_code_mem h i) (cycle_code_mem h j) hij)
    (fun i => edge_map F hadj (h.2.2 i))
include F hF hadj in
theorem cycle_contained {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    cycleGraph (n+3) ⊑ G := ⟨cycleCopy F hF hadj h⟩
include F hF hadj in
theorem false_of_short_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hlen : n+3 < 12)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length) : False := by
  obtain ⟨v,q,hq,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  have := hmin v q hq
  omega
include F hF hadj in
theorem false_of_odd_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hodd : Odd (n+3)) (hbip : G.IsBipartite) : False := by
  obtain ⟨v,q,_,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  obtain ⟨k,hk⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨m,hm⟩ := hodd
  omega
include F hF hadj in
theorem contains16_of_valid {c : List ℕ} (h : CycleValid es 13 c) :
    cycleGraph 16 ⊑ G := cycle_contained F hF hadj h
include F hF hadj in
theorem contains32_of_valid {c : List ℕ} (h : CycleValid es 29 c) :
    cycleGraph 32 ⊑ G := cycle_contained F hF hadj h
def DegreeFourValid (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) : Prop :=
  neighbors.length = 4 ∧ neighbors.Nodup ∧
    ∀ v ∈ neighbors, Edge es center v
instance (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) :
    Decidable (DegreeFourValid es center neighbors) := by
  unfold DegreeFourValid
  infer_instance
include F hF hadj in
theorem false_of_degree_four [Fintype V] [DecidableRel G.Adj]
    {center : ℕ} {neighbors : List ℕ} (h : DegreeFourValid es center neighbors)
    (hdeg : ∀ v, G.degree v ≤ 3) : False := by
  classical
  let N : Finset V := neighbors.toFinset.image F
  have hi : Set.InjOn F (↑neighbors.toFinset : Set ℕ) := by
    intro u hu v hv huv
    apply hF
    · exact edge_right_mem (h.2.2 u (List.mem_toFinset.mp hu))
    · exact edge_right_mem (h.2.2 v (List.mem_toFinset.mp hv))
    · exact huv
  have hcard : N.card = 4 := by
    rw [Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup h.2.1, h.1]
  have hsub : N ⊆ G.neighborFinset (F center) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr
      (edge_map F hadj (h.2.2 u (List.mem_toFinset.mp hu)))
  have hc := Finset.card_le_card hsub
  have hd := hdeg (F center)
  rw [hcard, G.card_neighborFinset_eq_degree] at hc
  omega
def CleanThetaData {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)
def ThetaValid (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) : Prop :=
  CycleValid es 9 a ∧ CycleValid es 9 b ∧
    (∀ i : Fin 12, (∃ j : Fin 12, codeAt a i = codeAt b j) ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → codeAt a i = codeAt b i)
instance (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) :
    Decidable (ThetaValid es l a b) := by
  unfold ThetaValid
  infer_instance
include F hF hadj in
theorem clean_theta_of_valid {l : ℕ} {a b : List ℕ} (h : ThetaValid es l a b) :
    CleanThetaData G l := by
  let A := cycleCopy F hF hadj h.1
  let B := cycleCopy F hF hadj h.2.1
  refine ⟨A,B,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨j,hj⟩
      apply (h.2.2.1 i).mp
      refine ⟨j,?_⟩
      exact hF (cycle_code_mem h.1 i) (cycle_code_mem h.2.1 j) hj.symm
    · intro hi
      obtain ⟨j,hj⟩ := (h.2.2.1 i).mpr hi
      exact ⟨j,congrArg F hj.symm⟩
  · intro i hi
    exact congrArg F (h.2.2.2 i hi)
end OddContact

/- Source: OddNextPatch.lean -/
/- Ported from checked Janus round8 witness semantics. Only namespace/imports
and the raw clean-theta type spelling differ; no theta exclusion is assumed. -/
namespace OddContact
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
  OddContact.copyOfLabelMap R.labels R.injective R.adjacent K codes hinj hactive hedges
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
end OddContact

/- Source: OddActualExtension.lean -/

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

/- Source: OddSupportSemantics.lean -/

/-! Equality of finite label supports implies equality of actual ranges.
No graph-theoretic exclusion or ambient cardinality premise is needed. -/
namespace OddContact
open SimpleGraph Function

def cycleCodeSupport (n : ℕ) (c : List ℕ) : Finset ℕ :=
  Finset.univ.image (codeAt c : Fin (n+3) → ℕ)

theorem range_eq_of_code_support_eq {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hs : Finset.univ.image a = Finset.univ.image b) :
    Set.range A = Set.range B := by
  ext v
  constructor
  · rintro ⟨i,hi⟩
    have hc : a i ∈ Finset.univ.image a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hs] at hc
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hc
    exact ⟨j,(hB j).trans ((congrArg F hj).trans ((hA i).symm.trans hi))⟩
  · rintro ⟨j,hj⟩
    have hc : b j ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [←hs] at hc
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
    exact ⟨i,(hA i).trans ((congrArg F hi).trans ((hB j).symm.trans hj))⟩

theorem code_support_ne_of_range_ne {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hne : Set.range A ≠ Set.range B) :
    Finset.univ.image a ≠ Finset.univ.image b := by
  intro he
  exact hne (range_eq_of_code_support_eq F a b A B hA hB he)

theorem mem_cycleCodeSupport_iff {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) (z : ℕ) : z ∈ cycleCodeSupport n c ↔ z ∈ c := by
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    have hb : i.val < c.length := by rw [hlen]; exact i.isLt
    apply List.mem_iff_get.mpr
    refine ⟨⟨i.val,hb⟩,?_⟩
    rw [←List.getD_eq_get c 0 ⟨i.val,hb⟩]
    exact hi
  · intro hz
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    let j : Fin (n+3) := ⟨i.val,by rw [←hlen]; exact i.isLt⟩
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    change c.getD i.val 0 = z
    rw [List.getD_eq_get c 0 i]
    exact hi

theorem cycleCodeSupport_eq_toFinset {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) : cycleCodeSupport n c = c.toFinset := by
  ext z
  simpa only [List.mem_toFinset] using mem_cycleCodeSupport_iff hlen z

def EdgeRealization.cycleCopy {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ} {c : List ℕ}
    (h : CycleValid es n c) : (cycleGraph (n+3)).Copy G :=
  OddContact.cycleCopy R.labels R.injective R.adjacent h

theorem EdgeRealization.cycleCopy_range_eq_of_support_eq {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n m : ℕ} {a b : List ℕ}
    (ha : CycleValid es n a) (hb : CycleValid es m b)
    (hs : a.toFinset = b.toFinset) :
    Set.range (R.cycleCopy ha) = Set.range (R.cycleCopy hb) := by
  apply range_eq_of_code_support_eq R.labels (codeAt a) (codeAt b)
    (R.cycleCopy ha) (R.cycleCopy hb) (fun _ => rfl) (fun _ => rfl)
  change cycleCodeSupport n a = cycleCodeSupport m b
  rw [cycleCodeSupport_eq_toFinset ha.1,cycleCodeSupport_eq_toFinset hb.1]
  exact hs

#print axioms range_eq_of_code_support_eq
#print axioms code_support_ne_of_range_ne
#print axioms cycleCodeSupport_eq_toFinset
#print axioms EdgeRealization.cycleCopy_range_eq_of_support_eq
end OddContact
