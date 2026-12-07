import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1954 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B','S','6','s','t','Q','J','I','H','S','6','s','t','Q','J','I','H','S','6','s','t','Q','J','I','H','S','6','s','t','Q','J','I','H','S','8','t','u','R','Q','J','I','H','s','S','8','I','J','Q','R','u','t','s','H']
theorem raw19_chunk_checked_1954 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1954 raw19ChunkInput1954=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1954 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1954 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1954 [] raw19_chunk_checked_1954
#print axioms raw19_chunk_evidence_1954

def raw19ChunkInput1978 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','6','J','Q','R','u','t','I','S','6','u','R','Q','J','I','t']
theorem raw19_chunk_checked_1978 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1978 raw19ChunkInput1978=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1978 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1978 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1978 [] raw19_chunk_checked_1978
#print axioms raw19_chunk_evidence_1978

def raw19ChunkInput2002 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B','S','6','F','E','D','Y','t','s','S','6','F','E','D','Y','t','s','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2002 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2002 raw19ChunkInput2002=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2002 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2002 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2002 [] raw19_chunk_checked_2002
#print axioms raw19_chunk_evidence_2002

def raw19ChunkInput2042 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B','S','4','E','D','Y','t','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2042 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2042 raw19ChunkInput2042=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2042 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2042 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2042 [] raw19_chunk_checked_2042
#print axioms raw19_chunk_evidence_2042

end FullTurnCertificate
