import Raw14ChunkedTransition

namespace FullTurnCertificate
open SimpleGraph

def raw14NextTargets : List NextTarget := raw14ChunkTargets

theorem raw14_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw14NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw14_chunked_transition avoid cover f

#print axioms raw14_transition
end FullTurnCertificate
