import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput197 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_197 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode197 raw14ChunkInput197=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_197 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode197 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput197 [] raw14_chunk_checked_197
#print axioms raw14_chunk_evidence_197

def raw14ChunkInput204 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_204 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode204 raw14ChunkInput204=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_204 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode204 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput204 [] raw14_chunk_checked_204
#print axioms raw14_chunk_evidence_204

def raw14ChunkInput211 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_211 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode211 raw14ChunkInput211=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_211 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput211 [] raw14_chunk_checked_211
#print axioms raw14_chunk_evidence_211

def raw14ChunkInput218 : List Char := ['D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','x','c','D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','x','c']
theorem raw14_chunk_checked_218 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode218 raw14ChunkInput218=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_218 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode218 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput218 [] raw14_chunk_checked_218
#print axioms raw14_chunk_evidence_218

end FullTurnCertificate
