import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1305 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3']
theorem raw20_chunk_checked_1305 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1305 raw20ChunkInput1305=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1305 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1305 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1305 [] raw20_chunk_checked_1305
#print axioms raw20_chunk_evidence_1305

def raw20ChunkInput1308 : List Char := ['O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1308 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1308 raw20ChunkInput1308=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1308 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1308 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1308 [] raw20_chunk_checked_1308
#print axioms raw20_chunk_evidence_1308

def raw20ChunkInput1311 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1311 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1311 raw20ChunkInput1311=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1311 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1311 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1311 [] raw20_chunk_checked_1311
#print axioms raw20_chunk_evidence_1311

def raw20ChunkInput1314 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1314 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1314 raw20ChunkInput1314=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1314 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1314 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1314 [] raw20_chunk_checked_1314
#print axioms raw20_chunk_evidence_1314

end FullTurnCertificate
