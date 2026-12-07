import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1233 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B']
theorem raw19_chunk_checked_1233 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1233 raw19ChunkInput1233=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1233 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1233 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1233 [] raw19_chunk_checked_1233
#print axioms raw19_chunk_evidence_1233

def raw19ChunkInput1241 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B']
theorem raw19_chunk_checked_1241 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1241 raw19ChunkInput1241=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1241 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1241 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1241 [] raw19_chunk_checked_1241
#print axioms raw19_chunk_evidence_1241

def raw19ChunkInput1246 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1246 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1246 raw19ChunkInput1246=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1246 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1246 [] raw19_chunk_checked_1246
#print axioms raw19_chunk_evidence_1246

def raw19ChunkInput1254 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1254 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1254 raw19ChunkInput1254=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1254 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1254 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1254 [] raw19_chunk_checked_1254
#print axioms raw19_chunk_evidence_1254

end FullTurnCertificate
