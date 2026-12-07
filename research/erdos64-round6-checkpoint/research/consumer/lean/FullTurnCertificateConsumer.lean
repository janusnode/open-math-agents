import FullTurnEnumeration
import FullTurnNatAdapter
import FullTurnPatchData

/-! A complete-leaf certificate consumer.  Every enumerated leaf is checked;
semantic completeness comes separately from enumerateContacts_complete.
Rejecting leaves carry actual witnesses, and N leaves carry actual next copies. -/

namespace FullTurnCertificate
open SimpleGraph Function

def LeafEvidence (es : List (ℕ × ℕ)) (targets : List NextTarget) : Prop :=
  (∃ w : RejectionWitness, WitnessValid es w) ∨
  ∃ (index : ℕ) (target : NextTarget) (codes : List ℕ), targets[index]?=some target ∧
    NextMapValid es target.vertexCount target.edges codes

def checkLeaf (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (List Char) :=
  match checkWitness es input with
  | some rest => some rest
  | none => match checkNext targets es input with
    | none => none
    | some (_,rest) => some rest

theorem leafEvidence_of_checked {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} (h : checkLeaf targets es input=some rest) :
    LeafEvidence es targets := by
  cases hw : checkWitness es input with
  | some tail =>
    obtain ⟨w,_,hv⟩ := checked_witness_exists hw
    exact Or.inl ⟨w,hv⟩
  | none =>
    cases hn : checkNext targets es input with
    | none => simp [checkLeaf,hw,hn] at h
    | some pair =>
      rcases pair with ⟨index,tail⟩
      obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
      exact Or.inr ⟨index,target,codes,ht,hv⟩

def ClosesTargets {V : Type*} (G : SimpleGraph V) (targets : List NextTarget) : Prop :=
  ∀ (index : ℕ) (target : NextTarget), targets[index]?=some target →
    ¬ (natEdgeGraph target.vertexCount target.edges) ⊑ G

theorem false_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    (R : EdgeRealization es G) (avoid : AvoidsWitnesses G)
    (hnext : ClosesTargets G targets) (h : LeafEvidence es targets) : False := by
  rcases h with ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact false_of_valid_witness R.labels R.injective R.adjacent avoid hw
  · exact hnext index target ht ⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩

theorem next_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    (R : EdgeRealization es G) (avoid : AvoidsWitnesses G)
    (h : LeafEvidence es targets) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  rcases h with ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact False.elim (false_of_valid_witness R.labels R.injective R.adjacent avoid hw)
  · exact ⟨index,target,ht,⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩⟩

def checkStates {n : ℕ} (targets : List NextTarget) (oldEdges : List (ℕ × ℕ)) :
    List (PartialState (Fin n)) → List Char → Option (List Char)
  | [],input => some input
  | state::states,input => do
      let rest ← checkLeaf targets (extensionEdges oldEdges (cycleLabel state.2)) input
      checkStates targets oldEdges states rest

/-- A successful consumer checks every member of the finite enumerator's
output.  No particular search order or uniqueness of leaves is assumed. -/
theorem evidence_of_checked_mem {n : ℕ} {targets : List NextTarget}
    {oldEdges : List (ℕ × ℕ)} {states : List (PartialState (Fin n))}
    {input rest : List Char} (h : checkStates targets oldEdges states input=some rest)
    {state : PartialState (Fin n)} (hm : state∈states) :
    LeafEvidence (extensionEdges oldEdges (cycleLabel state.2)) targets := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : checkLeaf targets (extensionEdges oldEdges (cycleLabel first.2)) input with
    | none => simp [checkStates,hl] at h
    | some tail =>
      have hs : checkStates targets oldEdges states tail=some rest := by
        simpa [checkStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact leafEvidence_of_checked hl
      · exact ih hs hm

/-- Finite endpoint labelling supplies the exact realization API consumed
by every rejecting or next-patch leaf certificate. -/
theorem extension_edge_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    Nonempty (EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G) := by
  obtain ⟨F,hF,_,_,hOldAdj,hNewAdj⟩ := nat_extension_realization f E hc
  have hend : ∀ u v, (u,v)∈extensionEdges oldEdges (cycleLabel contact) →
      u∈Set.range (@vertexLabel n contact) ∧ v∈Set.range (@vertexLabel n contact) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · have hh := hb (u,v) hold
      exact ⟨old_label_active ⟨u,hh.1⟩,old_label_active ⟨v,hh.2.1⟩⟩
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
      have hu := congrArg Prod.fst hi
      have hv := congrArg Prod.snd hi
      change cycleLabel contact i=u at hu
      change cycleLabel contact (i+1)=v at hv
      exact ⟨hu ▸ cycle_label_active contact i,hv ▸ cycle_label_active contact (i+1)⟩
  refine ⟨⟨F,hF.mono (vertices_subset_of_endpoints hend),?_⟩⟩
  intro u v huv
  rcases List.mem_append.mp huv with hold | hnew
  · have hh := hb (u,v) hold
    let a : Fin n := ⟨u,hh.1⟩
    let b : Fin n := ⟨v,hh.2.1⟩
    apply hOldAdj a b
    change a≠b ∧ ((a.val,b.val)∈oldEdges ∨ (b.val,a.val)∈oldEdges)
    refine ⟨?_,Or.inl hold⟩
    intro he
    exact hh.2.2 (congrArg Fin.val he)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
    have hu := congrArg Prod.fst hi
    have hv := congrArg Prod.snd hi
    change cycleLabel contact i=u at hu
    change cycleLabel contact (i+1)=v at hv
    rw [←hu,←hv]
    exact hNewAdj i (i+1) (DodecagonTheta.step_adj i)

theorem false_of_checked_actual_contact {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {targets : List NextTarget} {oldEdges : List (ℕ × ℕ)}
    {states : List (PartialState (Fin n))} {input rest : List Char}
    (hcheck : checkStates targets oldEdges states input=some rest)
    (avoid : AvoidsWitnesses G) (hnext : ClosesTargets G targets)
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact)
    (hm : (Finset.univ,contact)∈states) : False := by
  have he := evidence_of_checked_mem hcheck hm
  obtain ⟨R⟩ := extension_edge_realization oldEdges hb f E hc
  exact false_of_leafEvidence R avoid hnext he

theorem next_of_checked_actual_contact {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {targets : List NextTarget} {oldEdges : List (ℕ × ℕ)}
    {states : List (PartialState (Fin n))} {input rest : List Char}
    (hcheck : checkStates targets oldEdges states input=some rest)
    (avoid : AvoidsWitnesses G)
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact)
    (hm : (Finset.univ,contact)∈states) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have he := evidence_of_checked_mem hcheck hm
  obtain ⟨R⟩ := extension_edge_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid he

#print axioms evidence_of_checked_mem
#print axioms extension_edge_realization
#print axioms false_of_checked_actual_contact
end FullTurnCertificate
