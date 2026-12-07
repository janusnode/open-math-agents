import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4579 : List Char := ['S','8','w','v','u','X','B','A','9','8','S','8','u','v','w','8','9','A','B','X']
theorem raw19_chunk_checked_4579 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4579 raw19ChunkInput4579=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4579 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4579 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4579 [] raw19_chunk_checked_4579
#print axioms raw19_chunk_evidence_4579

def raw19ChunkInput4584 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B']
theorem raw19_chunk_checked_4584 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4584 raw19ChunkInput4584=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4584 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4584 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4584 [] raw19_chunk_checked_4584
#print axioms raw19_chunk_evidence_4584

def raw19ChunkInput4595 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_4595 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4595 raw19ChunkInput4595=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4595 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4595 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4595 [] raw19_chunk_checked_4595
#print axioms raw19_chunk_evidence_4595

def raw19ChunkInput4600 : List Char := ['O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','T','O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r','T','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S']
theorem raw19_chunk_checked_4600 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4600 raw19ChunkInput4600=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4600 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4600 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4600 [] raw19_chunk_checked_4600
#print axioms raw19_chunk_evidence_4600

end FullTurnCertificate
