import FullTurnCatalogueClosure
import FullTurnRawCatalog
import InitialThetaTwoClassification

/-! The literal stage ordering for all22 audited raw patches. The seven
initial/continuation stages use only strictly later targets. No individual
ground transition is asserted by these composition lemmas. -/

namespace FullTurnCertificate
open SimpleGraph

def rawCatalogue : Fin 22 → NextTarget :=
  ![rawPatch0.target,rawPatch1.target,rawPatch2.target,rawPatch3.target,
    rawPatch4.target,rawPatch5.target,rawPatch6.target,rawPatch7.target,
    rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,
    rawPatch12.target,rawPatch13.target,rawPatch14.target,rawPatch15.target,
    rawPatch16.target,rawPatch17.target,rawPatch18.target,rawPatch19.target,
    rawPatch20.target,rawPatch21.target]

def rawNextIndices (i : Fin 22) : List (Fin 22) :=
  if i.val<8 then [8,9,10,11,12,13]
  else if i.val<14 then [14,15,16,17,18]
  else if i.val<19 then [19,20,21]
  else []

def rawNextTargets (i : Fin 22) : List NextTarget := (rawNextIndices i).map rawCatalogue

def rawSeedIndices : List (Fin 22) := [0,1,2,3,4,5,6,7]

theorem rawNextIndices_ascending :
    ∀ i j : Fin 22, j∈rawNextIndices i → i.val<j.val := by decide

theorem initialRawSeedTargets_eq_catalogue :
    initialRawSeedTargets=rawSeedIndices.map rawCatalogue := by rfl

theorem raw_catalogue_excluded {V : Type*} {G : SimpleGraph V}
    (localClose : ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ∀ i : Fin 22, ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G :=
  catalogue_excluded_of_local_closures rawCatalogue rawNextIndices rawNextIndices_ascending localClose

theorem raw_seeds_closed {V : Type*} {G : SimpleGraph V}
    (closed : ∀ i : Fin 22,
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ClosesTargets G initialRawSeedTargets := by
  rw [initialRawSeedTargets_eq_catalogue]
  exact catalogue_targets_closed rawCatalogue closed rawSeedIndices

/-- All22 local certificate consequences suffice for the actual initial
theta2 exclusion. This theorem keeps those local obligations explicit. -/
theorem thetaTwo_excluded_of_raw_local_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (localClose : ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ¬ DodecagonTheta.CleanTheta G 2 :=
  initialThetaTwo_excluded_of_seed_closures avoid hcover hdeg
    (raw_seeds_closed (raw_catalogue_excluded localClose))

#print axioms rawNextIndices_ascending
#print axioms thetaTwo_excluded_of_raw_local_closures
end FullTurnCertificate
