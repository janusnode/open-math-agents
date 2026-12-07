import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1217 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C']
theorem raw20_chunk_checked_1217 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1217 raw20ChunkInput1217=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1217 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1217 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1217 [] raw20_chunk_checked_1217
#print axioms raw20_chunk_evidence_1217

def raw20ChunkInput1220 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_1220 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1220 raw20ChunkInput1220=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1220 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1220 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1220 [] raw20_chunk_checked_1220
#print axioms raw20_chunk_evidence_1220

def raw20ChunkInput1223 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3']
theorem raw20_chunk_checked_1223 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1223 raw20ChunkInput1223=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1223 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1223 [] raw20_chunk_checked_1223
#print axioms raw20_chunk_evidence_1223

def raw20ChunkInput1226 : List Char := ['O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1226 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1226 raw20ChunkInput1226=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1226 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1226 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1226 [] raw20_chunk_checked_1226
#print axioms raw20_chunk_evidence_1226

end FullTurnCertificate
