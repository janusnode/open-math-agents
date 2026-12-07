import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput5049 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','S','4','J','Q','r','I']
theorem raw19_chunk_checked_5049 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5049 raw19ChunkInput5049=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5049 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5049 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5049 [] raw19_chunk_checked_5049
#print axioms raw19_chunk_evidence_5049

def raw19ChunkInput5060 : List Char := ['C','G','0','1','2','C','D','Y','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','r','S','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','C','D','Y','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','J','K','0','B','A','9','8','7','6','l','S','R','Q','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_5060 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5060 raw19ChunkInput5060=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5060 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5060 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5060 [] raw19_chunk_checked_5060
#print axioms raw19_chunk_evidence_5060

def raw19ChunkInput5108 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','O','D','J','I','H','G','F','w','8','7','6','l','S','R','Q','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_5108 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5108 raw19ChunkInput5108=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5108 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5108 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5108 [] raw19_chunk_checked_5108
#print axioms raw19_chunk_evidence_5108

def raw19ChunkInput5156 : List Char := ['O','D','r','s','E','D','C','2','3','4','5','6','l','p','q','O','D','r','s','E','D','C','2','3','4','5','6','l','k','q','O','D','r','s','E','D','C','2','3','4','5','6','l','T','U','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','3','2','C','D','E','s','U','T','p','l','6','5','4','O','D','U','s','E','D','C','2','3','4','5','6','l','k','T']
theorem raw19_chunk_checked_5156 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5156 raw19ChunkInput5156=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5156 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5156 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5156 [] raw19_chunk_checked_5156
#print axioms raw19_chunk_evidence_5156

end FullTurnCertificate
