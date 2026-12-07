import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1241 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1241 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1241 raw20ChunkInput1241=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1241 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1241 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1241 [] raw20_chunk_checked_1241
#print axioms raw20_chunk_evidence_1241

def raw20ChunkInput1246 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_1246 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1246 raw20ChunkInput1246=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1246 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1246 [] raw20_chunk_checked_1246
#print axioms raw20_chunk_evidence_1246

def raw20ChunkInput1249 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_1249 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1249 raw20ChunkInput1249=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1249 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1249 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1249 [] raw20_chunk_checked_1249
#print axioms raw20_chunk_evidence_1249

def raw20ChunkInput1251 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C']
theorem raw20_chunk_checked_1251 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1251 raw20ChunkInput1251=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1251 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1251 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1251 [] raw20_chunk_checked_1251
#print axioms raw20_chunk_evidence_1251

end FullTurnCertificate
