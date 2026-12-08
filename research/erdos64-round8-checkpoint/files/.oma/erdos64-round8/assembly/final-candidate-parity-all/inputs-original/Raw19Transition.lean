import Raw19ChunkedTransition

namespace FullTurnCertificate
open SimpleGraph

def raw19NextTargets : List NextTarget := raw19ChunkTargets

theorem raw19_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw19NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw19_chunked_transition avoid cover f

#print axioms raw19_transition
end FullTurnCertificate
