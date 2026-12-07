import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6251 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','H','I','J','K']
theorem raw21_chunk_checked_6251 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6251 raw21ChunkInput6251=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6251 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6251 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6251 [] raw21_chunk_checked_6251
#print axioms raw21_chunk_evidence_6251

def raw21ChunkInput6264 : List Char := []
theorem raw21_chunk_checked_6264 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6264 raw21ChunkInput6264=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6264 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6264 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6264 [] raw21_chunk_checked_6264
#print axioms raw21_chunk_evidence_6264

def raw21ChunkInput6269 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','y','x','F','G','H','I','J','K']
theorem raw21_chunk_checked_6269 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6269 raw21ChunkInput6269=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6269 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6269 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6269 [] raw21_chunk_checked_6269
#print axioms raw21_chunk_evidence_6269

def raw21ChunkInput6279 : List Char := ['O','D','I','J','K','0','1','2','3','4','h','s','t','u','H','O','D','2','C','D','E','F','G','H','u','t','g','h','4','3']
theorem raw21_chunk_checked_6279 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6279 raw21ChunkInput6279=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6279 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6279 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6279 [] raw21_chunk_checked_6279
#print axioms raw21_chunk_evidence_6279

end FullTurnCertificate
