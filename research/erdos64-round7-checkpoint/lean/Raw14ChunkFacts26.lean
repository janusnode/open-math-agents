import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1150 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1150 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1150 raw14ChunkInput1150=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1150 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1150 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1150 [] raw14_chunk_checked_1150
#print axioms raw14_chunk_evidence_1150

def raw14ChunkInput1155 : List Char := ['C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1155 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1155 raw14ChunkInput1155=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1155 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1155 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1155 [] raw14_chunk_checked_1155
#print axioms raw14_chunk_evidence_1155

def raw14ChunkInput1160 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1160 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1160 raw14ChunkInput1160=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1160 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1160 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1160 [] raw14_chunk_checked_1160
#print axioms raw14_chunk_evidence_1160

def raw14ChunkInput1165 : List Char := ['O','D','J','b','c','x','y','z','5','4','3','2','1','0','K','O','D','b','J','K','0','1','2','3','4','5','z','y','x','c']
theorem raw14_chunk_checked_1165 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1165 raw14ChunkInput1165=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1165 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1165 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1165 [] raw14_chunk_checked_1165
#print axioms raw14_chunk_evidence_1165

end FullTurnCertificate
