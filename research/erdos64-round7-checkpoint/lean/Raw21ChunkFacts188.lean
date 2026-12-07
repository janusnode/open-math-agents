import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6289 : List Char := ['O','D','I','J','K','0','1','2','3','4','h','s','t','u','H','O','D','2','C','D','E','F','G','H','u','t','g','h','4','3']
theorem raw21_chunk_checked_6289 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6289 raw21ChunkInput6289=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6289 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6289 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6289 [] raw21_chunk_checked_6289
#print axioms raw21_chunk_evidence_6289

def raw21ChunkInput6302 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','u','I','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','m','u','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','I','J','K','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_6302 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6302 raw21ChunkInput6302=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6302 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6302 [] raw21_chunk_checked_6302
#print axioms raw21_chunk_evidence_6302

def raw21ChunkInput6321 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','I','J','K']
theorem raw21_chunk_checked_6321 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6321 raw21ChunkInput6321=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6321 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6321 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6321 [] raw21_chunk_checked_6321
#print axioms raw21_chunk_evidence_6321

def raw21ChunkInput6332 : List Char := []
theorem raw21_chunk_checked_6332 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6332 raw21ChunkInput6332=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6332 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6332 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6332 [] raw21_chunk_checked_6332
#print axioms raw21_chunk_evidence_6332

end FullTurnCertificate
