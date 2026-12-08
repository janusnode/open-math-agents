import CachedWordCore
import CoordinateCache
namespace FullTurnCertificate
open SimpleGraph
theorem rawPatch_transition_of_coordsCached {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldFastCoordinates (cachedFoldLeaf pool targets p.target.edges)
      (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  apply rawPatch_transition_of_cachedWord avoid cover p hp oracle lengths ho hl
    targets pool ids hpool (f:=f)
  simpa only [foldFastCoordinates_eq] using checked
end FullTurnCertificate
