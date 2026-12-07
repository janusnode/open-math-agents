import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3021 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C']
theorem raw20_chunk_checked_3021 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3021 raw20ChunkInput3021=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3021 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3021 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3021 [] raw20_chunk_checked_3021
#print axioms raw20_chunk_evidence_3021

def raw20ChunkInput3024 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3024 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3024 raw20ChunkInput3024=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3024 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3024 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3024 [] raw20_chunk_checked_3024
#print axioms raw20_chunk_evidence_3024

def raw20ChunkInput3027 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3027 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3027 raw20ChunkInput3027=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3027 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3027 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3027 [] raw20_chunk_checked_3027
#print axioms raw20_chunk_evidence_3027

def raw20ChunkInput3030 : List Char := ['O','D','w','v','u','t','s','X','D','C','2','3','4','5','6','O','D','w','v','u','t','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3030 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3030 raw20ChunkInput3030=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3030 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3030 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3030 [] raw20_chunk_checked_3030
#print axioms raw20_chunk_evidence_3030

end FullTurnCertificate
