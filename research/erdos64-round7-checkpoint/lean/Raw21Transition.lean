import Raw21ChunkedTransition

namespace FullTurnCertificate
open SimpleGraph

def raw21NextTargets : List NextTarget := raw21ChunkTargets

theorem raw21_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw21NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw21_chunked_transition avoid cover f

#print axioms raw21_transition
end FullTurnCertificate
