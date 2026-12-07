import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1317 : List Char := ['O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1317 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1317 raw20ChunkInput1317=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1317 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1317 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1317 [] raw20_chunk_checked_1317
#print axioms raw20_chunk_evidence_1317

def raw20ChunkInput1320 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_1320 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1320 raw20ChunkInput1320=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1320 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1320 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1320 [] raw20_chunk_checked_1320
#print axioms raw20_chunk_evidence_1320

def raw20ChunkInput1323 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1323 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1323 raw20ChunkInput1323=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1323 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1323 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1323 [] raw20_chunk_checked_1323
#print axioms raw20_chunk_evidence_1323

def raw20ChunkInput1326 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1326 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1326 raw20ChunkInput1326=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1326 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1326 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1326 [] raw20_chunk_checked_1326
#print axioms raw20_chunk_evidence_1326

end FullTurnCertificate
