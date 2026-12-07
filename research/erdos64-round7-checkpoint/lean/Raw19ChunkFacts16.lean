import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1346 : List Char := ['O','F','8','7','6','l','p','q','r','R','Q','J','K','0','B','A','9','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1346 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1346 raw19ChunkInput1346=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1346 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1346 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1346 [] raw19_chunk_checked_1346
#print axioms raw19_chunk_evidence_1346

def raw19ChunkInput1351 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_1351 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1351 raw19ChunkInput1351=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1351 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1351 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1351 [] raw19_chunk_checked_1351
#print axioms raw19_chunk_evidence_1351

def raw19ChunkInput1359 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_1359 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1359 raw19ChunkInput1359=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1359 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1359 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1359 [] raw19_chunk_checked_1359
#print axioms raw19_chunk_evidence_1359

def raw19ChunkInput1364 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B']
theorem raw19_chunk_checked_1364 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1364 raw19ChunkInput1364=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1364 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1364 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1364 [] raw19_chunk_checked_1364
#print axioms raw19_chunk_evidence_1364

end FullTurnCertificate
