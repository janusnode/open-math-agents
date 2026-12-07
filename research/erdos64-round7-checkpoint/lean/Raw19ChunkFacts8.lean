import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput976 : List Char := ['O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U']
theorem raw19_chunk_checked_976 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode976 raw19ChunkInput976=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_976 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode976 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput976 [] raw19_chunk_checked_976
#print axioms raw19_chunk_evidence_976

def raw19ChunkInput1005 : List Char := ['O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U']
theorem raw19_chunk_checked_1005 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1005 raw19ChunkInput1005=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1005 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1005 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1005 [] raw19_chunk_checked_1005
#print axioms raw19_chunk_evidence_1005

def raw19ChunkInput1013 : List Char := ['O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','t']
theorem raw19_chunk_checked_1013 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1013 raw19ChunkInput1013=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1013 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1013 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1013 [] raw19_chunk_checked_1013
#print axioms raw19_chunk_evidence_1013

def raw19ChunkInput1030 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1030 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1030 raw19ChunkInput1030=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1030 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1030 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1030 [] raw19_chunk_checked_1030
#print axioms raw19_chunk_evidence_1030

end FullTurnCertificate
