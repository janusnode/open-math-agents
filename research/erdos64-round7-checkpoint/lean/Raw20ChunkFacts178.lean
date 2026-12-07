import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4086 : List Char := ['O','D','Q','t','s','r','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4086 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4086 raw20ChunkInput4086=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4086 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4086 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4086 [] raw20_chunk_checked_4086
#print axioms raw20_chunk_evidence_4086

def raw20ChunkInput4088 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_4088 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4088 raw20ChunkInput4088=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4088 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4088 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4088 [] raw20_chunk_checked_4088
#print axioms raw20_chunk_evidence_4088

def raw20ChunkInput4090 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_4090 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4090 raw20ChunkInput4090=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4090 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4090 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4090 [] raw20_chunk_checked_4090
#print axioms raw20_chunk_evidence_4090

def raw20ChunkInput4092 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_4092 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4092 raw20ChunkInput4092=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4092 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4092 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4092 [] raw20_chunk_checked_4092
#print axioms raw20_chunk_evidence_4092

end FullTurnCertificate
