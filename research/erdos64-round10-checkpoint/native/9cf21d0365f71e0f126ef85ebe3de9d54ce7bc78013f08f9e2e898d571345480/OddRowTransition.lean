import OddAllPrunes
import OddSupportChoice
import OddFoldChecker
/-!
Actual-graph consequence of a complete positive row certificate. Concrete row
statements specialize all finite data/checks; no checker premise is intended to
be added to the original graph obligation. Both theta3 and theta5 remain allowed.
-/
namespace OddContact
open SimpleGraph Function

/-- Finite known-code support data agree with the actual recorded old faces. -/
def KnownFacesValid {n : ℕ} {H : SimpleGraph (Fin n)}
    (known : List (List ℕ)) (faces : List ((cycleGraph 12).Copy H)) : Prop :=
  ∀ c∈known, ∃ A∈faces, c.toFinset=Finset.univ.image (fun i => (A i).val)

def knownFaceCodes {n : ℕ} {H : SimpleGraph (Fin n)}
    (faces : List ((cycleGraph 12).Copy H)) : List (List ℕ) :=
  faces.map (fun A => List.ofFn (fun i => (A i).val))

lemma knownFaceCodes_valid {n : ℕ} {H : SimpleGraph (Fin n)}
    (faces : List ((cycleGraph 12).Copy H)) : KnownFacesValid (knownFaceCodes faces) faces := by
  intro c hc
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hc
  refine ⟨A,hA,?_⟩
  ext z
  simp only [List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]

lemma knownCodeSupport_false_of_actual_freshness {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E≠Set.range (f.comp A))
    (known : List (List ℕ)) (hknown : KnownFacesValid known faces)
    (contact : Fin 12 → Option (Fin n)) (F : ℕ → V)
    (hOld : ∀ u : Fin n, F u.val=f u)
    (hNew : ∀ i : Fin 12, F (cycleLabel contact i)=E i) :
    KnownCodeSupport known (cycleLabel contact) → False := by
  rintro ⟨index,c,hlookup,hs⟩
  have hc : c∈known := List.mem_of_getElem? hlookup
  obtain ⟨A,hA,hcodes⟩ := hknown c hc
  apply hnew A hA
  exact range_eq_of_code_support_eq F (cycleLabel contact) (fun i => (A i).val)
    E (fun i => f (A i)) (fun i => (hNew i).symm) (fun i => (hOld (A i)).symm)
    (hs.trans hcodes)

/-- Generic checked-row consequence. All finite checks/positive data are
explicit here; a concrete graph-row theorem discharges them with constants. -/
theorem row_transition_of_checked {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy (natEdgeGraph n oldEdges)))
    (hnew : ∀ A∈faces, Set.range E≠Set.range (f.comp A))
    (phase : (Fin 12 → Fin n) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (neighbors : Fin n → Finset (Fin n))
    (hneighbors : ∀ u v, v∈neighbors u → (natEdgeGraph n oldEdges).Adj u v)
    (oracle : Fin n → Fin n → Option (List (Fin n)))
    (ho : OracleValid (natEdgeGraph n oldEdges) oracle)
    (lengths : Fin n → Fin n → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : Fin n) (h1 : E 1=f anchor)
    (targets : List NextTarget) (known : List (List ℕ))
    (hknown : KnownFacesValid known faces) (input : List Char)
    (checked : checkEnumeration targets oldEdges known
      (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
      S m (faceFunctions faces) input=some []) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_phased hm avoid.degree hvt avoid.girth
    f E hE faces hnew phase hphase S m hroot hcover
    (allNecessaryPrune neighbors anchor lengths)
    (fun contact hc T a hfit => allNecessaryPrune_sound avoid.degree avoid.bipartite avoid.girth
      neighbors hneighbors oracle ho lengths hl anchor f E h1 hc T a hfit)
  have evidence := leafEvidence_of_exact_enumeration_mem checked hmem
  obtain ⟨R,hOld,hNew⟩ := actual_extension_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid
    (knownCodeSupport_false_of_actual_freshness f E faces hnew known hknown contact R.labels hOld hNew)
    evidence

#print axioms row_transition_of_checked
#print axioms knownCodeSupport_false_of_actual_freshness
end OddContact
