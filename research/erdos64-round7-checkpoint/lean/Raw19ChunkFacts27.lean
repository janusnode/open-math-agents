import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2176 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K']
theorem raw19_chunk_checked_2176 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2176 raw19ChunkInput2176=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2176 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2176 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2176 [] raw19_chunk_checked_2176
#print axioms raw19_chunk_evidence_2176

def raw19ChunkInput2185 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_2185 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2185 raw19ChunkInput2185=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2185 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2185 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2185 [] raw19_chunk_checked_2185
#print axioms raw19_chunk_evidence_2185

def raw19ChunkInput2194 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K','S','4','E','D','Y','t','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2194 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2194 raw19ChunkInput2194=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2194 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2194 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2194 [] raw19_chunk_checked_2194
#print axioms raw19_chunk_evidence_2194

def raw19ChunkInput2222 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2222 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2222 raw19ChunkInput2222=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2222 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2222 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2222 [] raw19_chunk_checked_2222
#print axioms raw19_chunk_evidence_2222

end FullTurnCertificate
