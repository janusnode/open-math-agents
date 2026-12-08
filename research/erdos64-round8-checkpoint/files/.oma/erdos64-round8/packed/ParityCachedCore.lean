import CachedWordCore
import ParityPrune
import SupportBitsCompatible
namespace FullTurnCertificate
open SimpleGraph
theorem rawPatch_transition_of_parityCached {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldSetCompatible (cachedFoldLeaf pool targets p.target.edges)
      (parityArcPrune (patchParityAnchor p hp) lengths)
      (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  apply rawPatch_transition_of_parityArcFolded avoid cover p hp oracle lengths ho hl
    targets (cachedFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => cachedFoldLeaf_sound hpool h) ids [] (f:=f)
  simpa only [foldSetCompatible_eq] using checked
end FullTurnCertificate
