import Raw18ChunkedTransition

namespace FullTurnCertificate
open SimpleGraph

def raw18NextTargets : List NextTarget := raw18ChunkTargets

theorem raw18_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw18NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw18_chunked_transition avoid cover f

#print axioms raw18_transition
end FullTurnCertificate
