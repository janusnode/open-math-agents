import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2898 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','r','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','r','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K']
theorem raw19_chunk_checked_2898 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2898 raw19ChunkInput2898=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2898 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2898 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2898 [] raw19_chunk_checked_2898
#print axioms raw19_chunk_evidence_2898

def raw19ChunkInput2910 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B']
theorem raw19_chunk_checked_2910 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2910 raw19ChunkInput2910=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2910 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2910 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2910 [] raw19_chunk_checked_2910
#print axioms raw19_chunk_evidence_2910

def raw19ChunkInput2922 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','4','E','D','Y','t','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','S','4','E','D','Y','t','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','4','D','Y','t','E','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','O','D','2','C','D','E','t','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','E','t','s','U','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_2922 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2922 raw19ChunkInput2922=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2922 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2922 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2922 [] raw19_chunk_checked_2922
#print axioms raw19_chunk_evidence_2922

def raw19ChunkInput3003 : List Char := ['C','G','4','5','6','7','P','G','F','E','D','Y','Z','a','b','c','d','e','C','G','4','5','6','7','P','G','F','E','D','Y','Z','a','b','c','d','e','S','4','E','D','Y','t','S','4','E','D','Y','t','C','G','0','1','2','C','D','E','t','s','r','S','T','U','V','W','X','B','S','4','E','D','Y','t','C','G','0','1','2','C','D','E','t','s','r','U','T','S','R','Q','J','K','S','4','E','D','Y','t','C','G','0','1','2','C','D','E','t','s','V','U','T','S','R','Q','J','K','S','A','H','G','P','7','6','l','R','Q','J','I','S','4','E','D','Y','t','S','A','H','G','P','7','6','l','R','Q','J','I','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','O','D','2','C','D','E','t','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','E','t','s','U','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K']
theorem raw19_chunk_checked_3003 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3003 raw19ChunkInput3003=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3003 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3003 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3003 [] raw19_chunk_checked_3003
#print axioms raw19_chunk_evidence_3003

end FullTurnCertificate
