import CoveredGraphEnumeration
import CoveredFoldChecker
import OddAllPrunes
import OddActualExtension

/-! Actual-graph consequence of a complete positive row certificate. The finite
data and exhaustion are explicit here and discharged by concrete row modules.
No matching, vertex-transitivity, or theta3 absence hypothesis is used. -/
namespace CoveredContact
open SimpleGraph Function
open OddContact (NextTarget natEdgeGraph AvoidsBadWitnesses CleanThetaData
  OracleValid LengthSummaryValid allNecessaryPrune)

theorem row_transition_of_checked {n : ℕ} {V : Type*} [Fintype V]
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
    (targets : List NextTarget) (input : List Char)
    (checked : checkEnumeration targets oldEdges (allNecessaryPrune neighbors anchor lengths)
      S m (faceFunctions faces) input=some []) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_enumerated avoid.degree avoid.girth
    avoid.no16 h5 f E faces hnew S m hroot hcover
    (allNecessaryPrune neighbors anchor lengths)
    (fun contact hc T a hfit => OddContact.allNecessaryPrune_sound avoid.degree
      avoid.bipartite avoid.girth neighbors hneighbors oracle ho lengths hl anchor
      f E h1 hc T a hfit)
  have evidence : LeafEvidence (OddContact.extensionEdges oldEdges (OddContact.cycleLabel contact)) targets :=
    leafEvidence_of_exact_enumeration_mem checked hmem
  obtain ⟨R,_,_⟩ := OddContact.actual_extension_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid h5 evidence

#print axioms row_transition_of_checked
end CoveredContact
