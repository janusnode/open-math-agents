import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4140 : List Char := ['O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4140 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4140 raw20ChunkInput4140=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4140 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4140 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4140 [] raw20_chunk_checked_4140
#print axioms raw20_chunk_evidence_4140

def raw20ChunkInput4143 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4143 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4143 raw20ChunkInput4143=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4143 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4143 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4143 [] raw20_chunk_checked_4143
#print axioms raw20_chunk_evidence_4143

def raw20ChunkInput4146 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4146 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4146 raw20ChunkInput4146=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4146 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4146 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4146 [] raw20_chunk_checked_4146
#print axioms raw20_chunk_evidence_4146

def raw20ChunkInput4149 : List Char := ['O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4149 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4149 raw20ChunkInput4149=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4149 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4149 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4149 [] raw20_chunk_checked_4149
#print axioms raw20_chunk_evidence_4149

end FullTurnCertificate
