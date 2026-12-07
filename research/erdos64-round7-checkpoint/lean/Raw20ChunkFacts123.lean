import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2997 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2997 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2997 raw20ChunkInput2997=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2997 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2997 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2997 [] raw20_chunk_checked_2997
#print axioms raw20_chunk_evidence_2997

def raw20ChunkInput3000 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3000 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3000 raw20ChunkInput3000=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3000 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3000 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3000 [] raw20_chunk_checked_3000
#print axioms raw20_chunk_evidence_3000

def raw20ChunkInput3003 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3003 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3003 raw20ChunkInput3003=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3003 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3003 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3003 [] raw20_chunk_checked_3003
#print axioms raw20_chunk_evidence_3003

def raw20ChunkInput3006 : List Char := ['S','A','w','6','5','4','3','e','d','t','u','v','S','A','w','6','5','4','3','e','d','t','u','v']
theorem raw20_chunk_checked_3006 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3006 raw20ChunkInput3006=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3006 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3006 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3006 [] raw20_chunk_checked_3006
#print axioms raw20_chunk_evidence_3006

end FullTurnCertificate
