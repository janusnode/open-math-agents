import OddNecessaryPrunes
/-! Small positive root-path rows and necessary degree/parity pruning.
A row needs only one checked path per old label; no shortest-distance or
negative lookup assertion is required. -/
namespace OddContact
open SimpleGraph Function
section Rows
variable {U : Type*} [DecidableEq U]

def rootedOracle (anchor : U) (paths : U → List U) (u v : U) : Option (List U) :=
  if u=anchor then some (paths v) else none

def rootedLengths (anchor : U) (paths : U → List U) (u v : U) : Option ℕ :=
  if u=anchor then some ((paths v).length-1) else none

theorem rootedOracle_valid (H : SimpleGraph U) (anchor : U) (paths : U → List U)
    (hp : ∀ v, OldPathValid H anchor v (paths v)) : OracleValid H (rootedOracle anchor paths) := by
  intro u v
  by_cases hu : u=anchor
  · subst u
    simpa only [rootedOracle,ite_true,OracleEntryValid] using hp v
  · simp only [rootedOracle,hu,ite_false,OracleEntryValid]

theorem rootedLengths_valid (anchor : U) (paths : U → List U) :
    LengthSummaryValid (rootedOracle anchor paths) (rootedLengths anchor paths) := by
  intro u v d hd
  by_cases hu : u=anchor
  · simp only [rootedLengths,hu,ite_true,Option.some.injEq] at hd
    refine ⟨paths v,?_,hd⟩
    simp only [rootedOracle,hu,ite_true]
  · simp only [rootedLengths,hu,ite_false] at hd
    cases hd

def degreeParityPrune (neighbors : U → Finset U) (anchor : U)
    (paths : U → List U) (state : PartialState U) : Bool :=
  degreePruneBool neighbors state.2 && parityPrune anchor (rootedLengths anchor paths) state

theorem degreeParityPrune_sound {V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3) (hbip : G.IsBipartite)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (anchor : U) (paths : U → List U) (hp : ∀ v, OldPathValid H anchor v (paths v))
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) (h1 : E 1=f anchor)
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    degreeParityPrune neighbors anchor paths (S,m)=true := by
  simp only [degreeParityPrune,Bool.and_eq_true]
  exact ⟨degreePruneBool_sound hdeg neighbors hneighbors f E hc hm,
    parityPrune_sound hbip (rootedOracle anchor paths) (rootedOracle_valid H anchor paths hp)
      (rootedLengths anchor paths) (rootedLengths_valid anchor paths) anchor f E h1 hc S m hm⟩
end Rows

#print axioms degreeParityPrune_sound
end OddContact
