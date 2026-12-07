import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1313 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','O','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1313 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1313 raw14ChunkInput1313=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1313 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1313 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1313 [] raw14_chunk_checked_1313
#print axioms raw14_chunk_evidence_1313

def raw14ChunkInput1329 : List Char := ['O','D','T','S','R','x','y','z','5','4','3','2','1','0','B','O','D','3','a','Z','t','u','Q','R','S','T','B','0','1','2']
theorem raw14_chunk_checked_1329 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1329 raw14ChunkInput1329=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1329 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1329 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1329 [] raw14_chunk_checked_1329
#print axioms raw14_chunk_evidence_1329

def raw14ChunkInput1335 : List Char := ['O','D','N','O','P','x','y','z','5','4','3','2','1','L','M','O','D','S','T','B','0','1','2','3','a','Z','t','u','Q','R']
theorem raw14_chunk_checked_1335 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1335 raw14ChunkInput1335=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1335 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1335 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1335 [] raw14_chunk_checked_1335
#print axioms raw14_chunk_evidence_1335

def raw14ChunkInput1341 : List Char := ['C','G','1','2','3','4','5','z','y','x','S','R','Q','P','O','N','M','L','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','R','S','T','B']
theorem raw14_chunk_checked_1341 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1341 raw14ChunkInput1341=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1341 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1341 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1341 [] raw14_chunk_checked_1341
#print axioms raw14_chunk_evidence_1341

end FullTurnCertificate
