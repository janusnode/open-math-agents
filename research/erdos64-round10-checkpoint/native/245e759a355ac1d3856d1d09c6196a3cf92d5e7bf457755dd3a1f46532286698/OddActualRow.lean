import OddPhaseConstraints
import OddRowTransition
import RootCaseCover
import CycleOrientation
/-! A reusable actual-graph transition for a completely certified finite row.
Every finite condition is stored in the row; actual-G callers supply only the
counterexample hypotheses and an old-model copy. Targets may be a strict suffix. -/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open ThetaFiveMissing.Orientation

structure CertifiedRow (n : ℕ) where
  edges : List (ℕ × ℕ)
  bounds : ∀ e∈edges, e.1<n ∧ e.2<n ∧ e.1≠e.2
  center : Fin n
  anchor : Fin n
  portP : Fin n
  portQ : Fin n
  adj_anchor : (natEdgeGraph n edges).Adj center anchor
  adj_portP : (natEdgeGraph n edges).Adj center portP
  adj_portQ : (natEdgeGraph n edges).Adj center portQ
  distinctAP : anchor≠portP
  distinctAQ : anchor≠portQ
  distinctPQ : portP≠portQ
  k : ℕ
  indexed : Fin k → (cycleGraph 12).Copy (natEdgeGraph n edges)
  copies : List ((cycleGraph 12).Copy (natEdgeGraph n edges))
  copies_indexed : ∀ A∈copies, ∃ a, A=indexed a
  links : List (PhaseConstraint k)
  stored : Fin k → Fin 2
  shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c
  unique : ∀ sigma : Fin k → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored
  phase : (Fin 12 → Fin n) → Fin 2
  phase_binding : ∀ a, phase (fun i => indexed a i)=stored a
  centerFace : Fin k
  centerPos : Fin 12
  centerFace_eq : indexed centerFace centerPos=center
  centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor
  familyVertex : Fin n
  family : SupportFamily (natEdgeGraph n edges) familyVertex 3
  knownCount : ℕ
  known : Fin knownCount → (cycleGraph 12).Copy (natEdgeGraph n edges)
  known_small : knownCount<3
  known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin knownCount, Set.range A=Set.range (known j)
  S : Finset (Fin n)
  root_supportP : rowRootSupport center anchor portP portQ=S
  root_supportQ : rowRootSupport center anchor portQ portP=S
  faces_cover : supportAfter S (faceFunctions copies)=Finset.univ
  neighbors : Fin n → Finset (Fin n)
  neighbors_valid : ∀ u v, v∈neighbors u → (natEdgeGraph n edges).Adj u v
  oracle : Fin n → Fin n → Option (List (Fin n))
  oracle_valid : OracleValid (natEdgeGraph n edges) oracle
  lengths : Fin n → Fin n → Option ℕ
  lengths_valid : LengthSummaryValid oracle lengths
  targets : List NextTarget
  inputP : List Char
  inputQ : List Char
  checkedP : checkEnumeration targets edges []
    (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
    S (rowRootAssignment center anchor portP) (faceFunctions copies) inputP=some []
  checkedQ : checkEnumeration targets edges []
    (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
    S (rowRootAssignment center anchor portQ) (faceFunctions copies) inputQ=some []

/-- All finite facts are fields of a checked row, and no graph condition is
hidden in them. Both nonmatching ports and the absent third neighbour are used. -/
theorem CertifiedRow.next_copy {n : ℕ} (row : CertifiedRow n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : (natEdgeGraph n row.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), row.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hp := stored_phases_of_constraints hm hvt avoid.girth f row.indexed row.links row.stored
    row.shared row.unique
  have hanchor : mate hm (f row.center)=f row.anchor := by
    have h := hp.2 row.centerFace row.centerPos
    rw [row.centerFace_eq,row.centerMate_eq] at h
    exact h
  have hphase : ∀ A∈row.copies, ∀ i : Fin 12,
      mate hm (f (A i))=f (A (i+1)) ↔ i.val%2=(row.phase (fun j => A j)).val := by
    intro A hA i
    obtain ⟨a,rfl⟩ := row.copies_indexed A hA
    rw [row.phase_binding a]
    exact hp.1 a i
  obtain ⟨E,h0,h1,hmatch,hnew⟩ := fresh_matched_cycle hm hvt avoid.girth row.family f hanchor
    row.copies row.known row.known_small row.known_at_center
  let K := centerFirst E
  have hK0 : K 0=f row.center := by simpa only [K,centerFirst_zero] using h1
  have hK1 : K 1=f row.anchor := by simpa only [K,centerFirst_one] using h0
  have hKM : mate hm (K 0)=K 1 := matching_centerFirst hm hvt E hmatch
  have hKN : ∀ A∈row.copies, Set.range K≠Set.range (f.comp A) := by
    intro A hA he
    exact hnew A hA ((range_centerFirst E).symm.trans he)
  have hknown : KnownFacesValid [] row.copies := by intro c hc; simp at hc
  rcases OldOrFresh.both_root_cases_cover hdeg avoid.girth f K row.center row.anchor row.portP row.portQ
    row.adj_anchor row.adj_portP row.adj_portQ row.distinctAP row.distinctAQ row.distinctPQ hK0 hK1 with
    ⟨_,hr⟩ | ⟨_,hr⟩
  · rw [row.root_supportP] at hr
    exact row_transition_of_checked avoid hm hvt row.edges row.bounds f K hKM row.copies hKN
      row.phase hphase row.S (rowRootAssignment row.center row.anchor row.portP) hr row.faces_cover
      row.neighbors row.neighbors_valid row.oracle row.oracle_valid row.lengths row.lengths_valid
      row.anchor hK1 row.targets [] hknown row.inputP row.checkedP
  · rw [row.root_supportQ] at hr
    exact row_transition_of_checked avoid hm hvt row.edges row.bounds f K hKM row.copies hKN
      row.phase hphase row.S (rowRootAssignment row.center row.anchor row.portQ) hr row.faces_cover
      row.neighbors row.neighbors_valid row.oracle row.oracle_valid row.lengths row.lengths_valid
      row.anchor hK1 row.targets [] hknown row.inputQ row.checkedQ

#print axioms CertifiedRow.next_copy
end OddContact
