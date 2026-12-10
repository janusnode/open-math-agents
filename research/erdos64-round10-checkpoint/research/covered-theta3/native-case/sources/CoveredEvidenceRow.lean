import CoveredActualRow
/-! Finite evidence can be checked in bounded chunks. The final structure
contains only a finite enumeration fact; its actual-graph construction is
proved here from full turn coverage, without matching or a theta3 exclusion. -/
namespace CoveredContact
open SimpleGraph Function
open OddContact (NextTarget natEdgeGraph AvoidsBadWitnesses CleanThetaData
  OracleValid LengthSummaryValid allNecessaryPrune)

theorem row_transition_of_evidence {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (h5 : ¬CleanThetaData G 5)
    (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy (natEdgeGraph n oldEdges)))
    (hnew : ∀ A∈faces, Set.range E≠Set.range (f.comp A))
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (neighbors : Fin n → Finset (Fin n))
    (hneighbors : ∀ u v, v∈neighbors u → (natEdgeGraph n oldEdges).Adj u v)
    (oracle : Fin n → Fin n → Option (List (Fin n)))
    (ho : OracleValid (natEdgeGraph n oldEdges) oracle)
    (lengths : Fin n → Fin n → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : Fin n) (h1 : E 1=f anchor)
    (targets : List NextTarget)
    (hevidence : ∀ state∈enumerateStates (allNecessaryPrune neighbors anchor lengths)
      S m (faceFunctions faces),
      LeafEvidence (OddContact.extensionEdges oldEdges (OddContact.cycleLabel state.2)) targets) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_enumerated avoid.degree avoid.girth
    avoid.no16 h5 f E faces hnew S m hroot hcover
    (allNecessaryPrune neighbors anchor lengths)
    (fun contact hc T a hfit => OddContact.allNecessaryPrune_sound avoid.degree
      avoid.bipartite avoid.girth neighbors hneighbors oracle ho lengths hl anchor
      f E h1 hc T a hfit)
  have evidence : LeafEvidence (OddContact.extensionEdges oldEdges (OddContact.cycleLabel contact)) targets :=
    hevidence _ hmem
  obtain ⟨R,_,_⟩ := OddContact.actual_extension_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid h5 evidence


structure CertifiedEvidenceRow (n : ℕ) where
  edges : List (ℕ × ℕ)
  bounds : ∀ e∈edges, e.1<n ∧ e.2<n ∧ e.1≠e.2
  center : Fin n
  portP : Fin n
  portQ : Fin n
  unused : Fin n
  adjP : (natEdgeGraph n edges).Adj portP center
  adjQ : (natEdgeGraph n edges).Adj center portQ
  adjUnused : (natEdgeGraph n edges).Adj center unused
  ports_ne : portP≠portQ
  unusedP : unused≠portP
  unusedQ : unused≠portQ
  S : Finset (Fin n)
  S_eq : S=insert unused (assignmentSupport (rootContact portP center portQ))
  faces : List ((cycleGraph 12).Copy (natEdgeGraph n edges))
  cover : supportAfter S (faceFunctions faces)=Finset.univ
  face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin n),
    rootContact portP center portQ i=some u ∧ u∉Set.range A
  neighbors : Fin n → Finset (Fin n)
  neighbors_valid : ∀ u v, v∈neighbors u → (natEdgeGraph n edges).Adj u v
  oracle : Fin n → Fin n → Option (List (Fin n))
  oracle_valid : OracleValid (natEdgeGraph n edges) oracle
  lengths : Fin n → Fin n → Option ℕ
  lengths_valid : LengthSummaryValid oracle lengths
  targets : List NextTarget
  evidence : ∀ state∈enumerateStates
    (OddContact.allNecessaryPrune neighbors center lengths) S
    (rootContact portP center portQ) (faceFunctions faces),
    LeafEvidence (OddContact.extensionEdges edges (OddContact.cycleLabel state.2)) targets

theorem CertifiedEvidenceRow.next_copy {n : ℕ} (row : CertifiedEvidenceRow n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (f : (natEdgeGraph n row.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), row.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,h0,h1,h2⟩ := hturn (f row.portP) (f row.center) (f row.portQ)
    (f.toHom.map_rel' row.adjP) (f.toHom.map_rel' row.adjQ)
    (fun h => row.ports_ne (f.injective h))
  have hext : ∀ i u, rootContact row.portP row.center row.portQ i=some u → E i=f u := by
    intro i u hi
    by_cases hzero : i=0
    · subst i
      have hu : row.portP=u := by simpa [rootContact] using hi
      simpa only [←hu] using h0
    by_cases hone : i=1
    · subst i
      have hu : row.center=u := by simpa [rootContact] using hi
      simpa only [←hu] using h1
    by_cases htwo : i=2
    · subst i
      have hu : row.portQ=u := by simpa [rootContact] using hi
      simpa only [←hu] using h2
    · simp [rootContact,hzero,hone,htwo] at hi
  have hroot0 := rootExact_of_forced E.injective
    (rootContact row.portP row.center row.portQ) hext
  have hnot : f row.unused∉Set.range E := by
    apply unused_neighbor_not_on_cycle avoid.girth E 1 (f row.unused)
    · rw [h1]
      exact f.toHom.map_rel' row.adjUnused
    · change f row.unused≠E 2
      rw [h2]
      exact fun h => row.unusedQ (f.injective h)
    · change f row.unused≠E 0
      rw [h0]
      exact fun h => row.unusedP (f.injective h)
  have hroot : RootExact f E row.S (rootContact row.portP row.center row.portQ) := by
    rw [row.S_eq]
    exact hroot0.insert_absent row.unused hnot
  have hnew : ∀ A∈row.faces, Set.range E≠Set.range (f.comp A) := by
    intro A hA heq
    obtain ⟨i,u,hmu,hu⟩ := row.face_miss A hA
    have hei := hext i u hmu
    have hm : E i∈Set.range (f.comp A) := heq ▸ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hm
    apply hu
    exact ⟨j,f.injective (hj.trans hei)⟩
  exact row_transition_of_evidence avoid h5 row.edges row.bounds f E row.faces hnew
    row.S (rootContact row.portP row.center row.portQ) hroot row.cover
    row.neighbors row.neighbors_valid row.oracle row.oracle_valid row.lengths
    row.lengths_valid row.center h1 row.targets row.evidence


#print axioms row_transition_of_evidence
#print axioms CertifiedEvidenceRow.next_copy
end CoveredContact
