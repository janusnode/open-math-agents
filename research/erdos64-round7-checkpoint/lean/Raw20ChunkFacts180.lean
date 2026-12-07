import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4104 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4104 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4104 raw20ChunkInput4104=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4104 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4104 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4104 [] raw20_chunk_checked_4104
#print axioms raw20_chunk_evidence_4104

def raw20ChunkInput4107 : List Char := ['O','D','Q','t','s','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','t','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_4107 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4107 raw20ChunkInput4107=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4107 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4107 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4107 [] raw20_chunk_checked_4107
#print axioms raw20_chunk_evidence_4107

def raw20ChunkInput4110 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','t','s','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_4110 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4110 raw20ChunkInput4110=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4110 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4110 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4110 [] raw20_chunk_checked_4110
#print axioms raw20_chunk_evidence_4110

def raw20ChunkInput4113 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_4113 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4113 raw20ChunkInput4113=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4113 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4113 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4113 [] raw20_chunk_checked_4113
#print axioms raw20_chunk_evidence_4113

end FullTurnCertificate
