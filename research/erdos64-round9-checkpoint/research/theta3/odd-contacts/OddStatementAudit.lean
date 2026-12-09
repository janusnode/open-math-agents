import OddFilteredEnumeration
import OddPruneRows
/-! Literal statement audit and the directly usable phase/degree/parity
composition. Every state filter below has a graph-necessary proof. -/
namespace OddContact
open SimpleGraph Function

theorem actual_contacts_phase_degree_parity {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hbip : G.IsBipartite)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (phase : (Fin 12 → U) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (anchor : U) (paths : U → List U) (hp : ∀ v, OldPathValid H anchor v (paths v))
    (h1 : E 1=f anchor) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact)∈enumerateFilteredStates
        (fun A => patternMatePhase (phase A)) (degreeParityPrune neighbors anchor paths)
        S m (faceFunctions faces) := by
  apply actual_contacts_phased hm hdeg hvt hmin f E hE faces hnew phase hphase
    S m hroot hcover (degreeParityPrune neighbors anchor paths)
  intro contact hc T a hfit
  exact degreeParityPrune_sound hdeg hbip neighbors hneighbors anchor paths hp f E h1 hc T a hfit

/-- Expanded assumptions of the unpruned graph-to-enumeration bridge. In
particular there is no no-theta3/no-theta5/noC16/full-turn premise. -/
example (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n))
    (matching : ∀ v, ∃! w, G.Adj v w ∧ ∀ C : (cycleGraph 12).Copy G,
      v∈Set.range C → w∈Set.range C)
    (degree : ∀ v, G.degree v ≤ 3)
    (transitive : ∀ x y, ∃ g : G ≃g G, g x=y)
    (girth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (newSupport : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (m : Fin 12 → Option (Fin n))
    (forced : ∀ i u, m i=some u → E i=f u)
    (cover : supportAfter (assignmentSupport m) (faceFunctions faces)=Finset.univ) :
    ∃ contact : Fin 12 → Option (Fin n),
      (∀ i u, contact i=some u ↔ E i=f u) ∧
      Fits contact (assignmentSupport m) m ∧
      (Finset.univ,contact)∈enumerateStates (fun _ => true)
        (assignmentSupport m) m (faceFunctions faces) :=
  actual_contacts_forced_root matching degree transitive girth f E faces newSupport m forced cover

#print axioms actual_contacts_phase_degree_parity
#print axioms actual_contacts_forced_root
#print axioms patternMatePhase_required
end OddContact
