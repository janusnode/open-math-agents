import Raw20ChunkedTransition

namespace FullTurnCertificate
open SimpleGraph

def raw20NextTargets : List NextTarget := raw20ChunkTargets

theorem raw20_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw20NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw20_chunked_transition avoid cover f

#print axioms raw20_transition
end FullTurnCertificate
