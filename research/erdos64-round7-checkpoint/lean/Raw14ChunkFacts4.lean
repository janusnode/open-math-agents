import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput141 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_141 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode141 raw14ChunkInput141=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_141 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode141 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput141 [] raw14_chunk_checked_141
#print axioms raw14_chunk_evidence_141

def raw14ChunkInput148 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_148 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode148 raw14ChunkInput148=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_148 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode148 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput148 [] raw14_chunk_checked_148
#print axioms raw14_chunk_evidence_148

def raw14ChunkInput155 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_155 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode155 raw14ChunkInput155=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_155 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode155 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput155 [] raw14_chunk_checked_155
#print axioms raw14_chunk_evidence_155

def raw14ChunkInput162 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_162 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode162 raw14ChunkInput162=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_162 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode162 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput162 [] raw14_chunk_checked_162
#print axioms raw14_chunk_evidence_162

end FullTurnCertificate
