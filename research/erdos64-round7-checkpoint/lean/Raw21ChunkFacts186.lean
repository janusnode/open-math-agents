import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6194 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','w','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','S','4','w','I','J','U','S','4','w','I','J','U']
theorem raw21_chunk_checked_6194 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6194 raw21ChunkInput6194=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6194 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6194 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6194 [] raw21_chunk_checked_6194
#print axioms raw21_chunk_evidence_6194

def raw21ChunkInput6211 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_6211 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6211 raw21ChunkInput6211=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6211 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6211 [] raw21_chunk_checked_6211
#print axioms raw21_chunk_evidence_6211

def raw21ChunkInput6228 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','y','x','T','G','H','I','J','K']
theorem raw21_chunk_checked_6228 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6228 raw21ChunkInput6228=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6228 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6228 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6228 [] raw21_chunk_checked_6228
#print axioms raw21_chunk_evidence_6228

def raw21ChunkInput6241 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','y','x','F','G','H','I','J','K']
theorem raw21_chunk_checked_6241 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6241 raw21ChunkInput6241=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6241 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6241 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6241 [] raw21_chunk_checked_6241
#print axioms raw21_chunk_evidence_6241

end FullTurnCertificate
