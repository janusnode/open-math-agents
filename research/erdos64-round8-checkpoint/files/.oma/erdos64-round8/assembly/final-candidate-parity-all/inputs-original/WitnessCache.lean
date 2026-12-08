import FullTurnCertificateConsumer
namespace FullTurnCertificate

theorem CycleValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {n : ℕ} {c : List ℕ}
    (h : CycleValid es n c) : CycleValid fs n c :=
  ⟨h.1,h.2.1,fun i => edges _ _ (h.2.2 i)⟩

theorem DegreeFourValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {center : ℕ} {neighbors : List ℕ}
    (h : DegreeFourValid es center neighbors) : DegreeFourValid fs center neighbors :=
  ⟨h.1,h.2.1,fun v hv => edges _ _ (h.2.2 v hv)⟩

theorem ThetaValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {l : ℕ} {a b : List ℕ}
    (h : ThetaValid es l a b) : ThetaValid fs l a b :=
  ⟨CycleValid_mono edges h.1,CycleValid_mono edges h.2.1,h.2.2⟩

theorem WitnessValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {w : RejectionWitness}
    (h : WitnessValid es w) : WitnessValid fs w := by
  cases w with
  | degreeFour center neighbors => exact DegreeFourValid_mono edges h
  | shortCycle c => exact ⟨CycleValid_mono edges h.1,h.2⟩
  | oddCycle c => exact ⟨CycleValid_mono edges h.1,h.2⟩
  | cycle16 c => exact CycleValid_mono edges h
  | cycle32 c => exact CycleValid_mono edges h
  | theta l a b => exact ⟨h.1,ThetaValid_mono edges h.2⟩

def requiredCycleTail (first : ℕ) : ℕ → List ℕ → List (ℕ×ℕ)
  | u,[] => [(u,first)]
  | u,v::rest => (u,v)::requiredCycleTail first v rest

def requiredCycleEdges : List ℕ → List (ℕ×ℕ)
  | [] => []
  | first::rest => requiredCycleTail first first rest

def requiredEdges : RejectionWitness → List (ℕ×ℕ)
  | .degreeFour center neighbors => neighbors.map (fun v => (center,v))
  | .shortCycle c => requiredCycleEdges c
  | .oddCycle c => requiredCycleEdges c
  | .cycle16 c => requiredCycleEdges c
  | .cycle32 c => requiredCycleEdges c
  | .theta _ a b => requiredCycleEdges a ++ requiredCycleEdges b

theorem edge_preservation_of_pairwise {es fs : List (ℕ×ℕ)}
    (edges : ∀ e∈es, Edge fs e.1 e.2) : ∀ u v, Edge es u v → Edge fs u v := by
  intro u v h
  rcases h with h | h
  · exact edges (u,v) h
  · exact edge_symm (edges (v,u) h)

theorem WitnessValid_of_requiredEdges {es : List (ℕ×ℕ)} {w : RejectionWitness}
    (cached : WitnessValid (requiredEdges w) w)
    (edges : ∀ e∈requiredEdges w, Edge es e.1 e.2) : WitnessValid es w :=
  WitnessValid_mono (edge_preservation_of_pairwise edges) cached

def CachedWitnessSound (w : RejectionWitness) : Prop := WitnessValid (requiredEdges w) w

instance (w : RejectionWitness) : Decidable (CachedWitnessSound w) := by
  unfold CachedWitnessSound
  infer_instance

theorem leafEvidence_of_cachedWitness {es : List (ℕ×ℕ)} {targets : List NextTarget}
    {w : RejectionWitness} (cached : CachedWitnessSound w)
    (edges : ∀ e∈requiredEdges w, Edge es e.1 e.2) : LeafEvidence es targets :=
  Or.inl ⟨w,WitnessValid_of_requiredEdges cached edges⟩

#print axioms WitnessValid_mono
#print axioms WitnessValid_of_requiredEdges
#print axioms leafEvidence_of_cachedWitness
end FullTurnCertificate
