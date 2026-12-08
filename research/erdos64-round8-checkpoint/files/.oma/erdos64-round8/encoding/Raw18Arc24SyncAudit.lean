import Raw18Arc24Sync
namespace FullTurnCertificate
open SimpleGraph
theorem raw18_arc24_sync_actualG_type_audit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃index : ℕ, ∃target : NextTarget, raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := raw18_chunked_transition avoid cover f
#check raw18_arc24_sync_actualG_type_audit
#print axioms raw18_arc24_sync_actualG_type_audit
end FullTurnCertificate
