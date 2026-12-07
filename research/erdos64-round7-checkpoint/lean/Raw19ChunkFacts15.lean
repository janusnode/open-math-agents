import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1317 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K']
theorem raw19_chunk_checked_1317 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1317 raw19ChunkInput1317=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1317 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1317 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1317 [] raw19_chunk_checked_1317
#print axioms raw19_chunk_evidence_1317

def raw19ChunkInput1328 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B']
theorem raw19_chunk_checked_1328 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1328 raw19ChunkInput1328=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1328 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1328 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1328 [] raw19_chunk_checked_1328
#print axioms raw19_chunk_evidence_1328

def raw19ChunkInput1333 : List Char := ['O','F','8','7','6','l','p','q','r','R','Q','J','K','0','B','A','9','O','F','u','Q','J','K','0','1','2','3','4','5','6','7','P','w','v']
theorem raw19_chunk_checked_1333 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1333 raw19ChunkInput1333=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1333 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1333 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1333 [] raw19_chunk_checked_1333
#print axioms raw19_chunk_evidence_1333

def raw19ChunkInput1338 : List Char := ['O','F','8','7','6','l','p','q','r','R','Q','J','K','0','B','A','9','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','r','O','D','F','G','H','I','J','Q','R','S','a','Z','Y','D','E','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1338 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1338 raw19ChunkInput1338=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1338 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1338 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1338 [] raw19_chunk_checked_1338
#print axioms raw19_chunk_evidence_1338

end FullTurnCertificate
