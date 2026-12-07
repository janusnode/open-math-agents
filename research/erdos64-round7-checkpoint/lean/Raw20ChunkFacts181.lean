import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4116 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_4116 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4116 raw20ChunkInput4116=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4116 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4116 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4116 [] raw20_chunk_checked_4116
#print axioms raw20_chunk_evidence_4116

def raw20ChunkInput4119 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_4119 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4119 raw20ChunkInput4119=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4119 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4119 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4119 [] raw20_chunk_checked_4119
#print axioms raw20_chunk_evidence_4119

def raw20ChunkInput4122 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','t','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4122 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4122 raw20ChunkInput4122=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4122 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4122 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4122 [] raw20_chunk_checked_4122
#print axioms raw20_chunk_evidence_4122

def raw20ChunkInput4125 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4125 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4125 raw20ChunkInput4125=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4125 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4125 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4125 [] raw20_chunk_checked_4125
#print axioms raw20_chunk_evidence_4125

end FullTurnCertificate
