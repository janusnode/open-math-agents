import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1445 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','s','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','s','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_1445 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1445 raw19ChunkInput1445=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1445 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1445 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1445 [] raw19_chunk_checked_1445
#print axioms raw19_chunk_evidence_1445

def raw19ChunkInput1453 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_1453 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1453 raw19ChunkInput1453=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1453 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1453 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1453 [] raw19_chunk_checked_1453
#print axioms raw19_chunk_evidence_1453

def raw19ChunkInput1461 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1461 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1461 raw19ChunkInput1461=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1461 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1461 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1461 [] raw19_chunk_checked_1461
#print axioms raw19_chunk_evidence_1461

def raw19ChunkInput1469 : List Char := ['O','F','s','Q','J','K','0','1','2','3','4','5','6','l','p','q','r','O','F','s','Q','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1469 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1469 raw19ChunkInput1469=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1469 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1469 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1469 [] raw19_chunk_checked_1469
#print axioms raw19_chunk_evidence_1469

end FullTurnCertificate
