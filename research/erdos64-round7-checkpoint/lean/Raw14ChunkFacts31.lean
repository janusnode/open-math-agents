import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1254 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','c','d','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','c','d','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','e','d','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','e','d','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','c','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','c','w','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1254 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1254 raw14ChunkInput1254=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1254 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1254 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1254 [] raw14_chunk_checked_1254
#print axioms raw14_chunk_evidence_1254

def raw14ChunkInput1280 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','d','e','O','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1280 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1280 raw14ChunkInput1280=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1280 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1280 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1280 [] raw14_chunk_checked_1280
#print axioms raw14_chunk_evidence_1280

def raw14ChunkInput1291 : List Char := ['C','W','0','1','2','C','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','9','8','7','6','5','z','y','x','Q','R','S','T','B','C','W','0','1','2','C','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','9','8','7','6','5','z','y','x','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','x','Q','P','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','Q','P','d','c','b','J','K']
theorem raw14_chunk_checked_1291 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1291 raw14ChunkInput1291=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1291 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1291 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1291 [] raw14_chunk_checked_1291
#print axioms raw14_chunk_evidence_1291

def raw14ChunkInput1302 : List Char := ['C','W','0','1','L','M','N','O','P','Q','R','y','z','5','4','3','2','C','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','B','C','W','0','1','L','M','N','O','P','Q','R','y','z','5','4','3','2','C','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','R','Q','P','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','R','Q','P','d','c','b','J','K']
theorem raw14_chunk_checked_1302 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1302 raw14ChunkInput1302=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1302 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1302 [] raw14_chunk_checked_1302
#print axioms raw14_chunk_evidence_1302

end FullTurnCertificate
