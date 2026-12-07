import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1193 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1193 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1193 raw20ChunkInput1193=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1193 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1193 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1193 [] raw20_chunk_checked_1193
#print axioms raw20_chunk_evidence_1193

def raw20ChunkInput1196 : List Char := ['O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1196 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1196 raw20ChunkInput1196=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1196 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1196 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1196 [] raw20_chunk_checked_1196
#print axioms raw20_chunk_evidence_1196

def raw20ChunkInput1199 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','s','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1199 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1199 raw20ChunkInput1199=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1199 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1199 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1199 [] raw20_chunk_checked_1199
#print axioms raw20_chunk_evidence_1199

def raw20ChunkInput1202 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1202 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1202 raw20ChunkInput1202=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1202 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1202 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1202 [] raw20_chunk_checked_1202
#print axioms raw20_chunk_evidence_1202

end FullTurnCertificate
