import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1293 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1293 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1293 raw20ChunkInput1293=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1293 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1293 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1293 [] raw20_chunk_checked_1293
#print axioms raw20_chunk_evidence_1293

def raw20ChunkInput1296 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1296 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1296 raw20ChunkInput1296=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1296 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1296 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1296 [] raw20_chunk_checked_1296
#print axioms raw20_chunk_evidence_1296

def raw20ChunkInput1299 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C']
theorem raw20_chunk_checked_1299 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1299 raw20ChunkInput1299=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1299 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1299 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1299 [] raw20_chunk_checked_1299
#print axioms raw20_chunk_evidence_1299

def raw20ChunkInput1302 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_1302 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1302 raw20ChunkInput1302=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1302 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1302 [] raw20_chunk_checked_1302
#print axioms raw20_chunk_evidence_1302

end FullTurnCertificate
