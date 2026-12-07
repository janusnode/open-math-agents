import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1372 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1372 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1372 raw19ChunkInput1372=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1372 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1372 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1372 [] raw19_chunk_checked_1372
#print axioms raw19_chunk_evidence_1372

def raw19ChunkInput1380 : List Char := ['O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','s','O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r','s','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U']
theorem raw19_chunk_checked_1380 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1380 raw19ChunkInput1380=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1380 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1380 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1380 [] raw19_chunk_checked_1380
#print axioms raw19_chunk_evidence_1380

def raw19ChunkInput1388 : List Char := ['O','D','1','0','K','J','Q','R','S','w','P','O','N','M','L','O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','S','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U']
theorem raw19_chunk_checked_1388 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1388 raw19ChunkInput1388=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1388 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1388 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1388 [] raw19_chunk_checked_1388
#print axioms raw19_chunk_evidence_1388

def raw19ChunkInput1396 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_1396 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1396 raw19ChunkInput1396=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1396 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1396 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1396 [] raw19_chunk_checked_1396
#print axioms raw19_chunk_evidence_1396

end FullTurnCertificate
