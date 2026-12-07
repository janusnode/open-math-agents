import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3074 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','8','7','6','l','p','T','U','V','W','X','B','A','9','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w']
theorem raw19_chunk_checked_3074 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3074 raw19ChunkInput3074=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3074 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3074 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3074 [] raw19_chunk_checked_3074
#print axioms raw19_chunk_evidence_3074

def raw19ChunkInput3117 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_3117 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3117 raw19ChunkInput3117=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3117 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3117 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3117 [] raw19_chunk_checked_3117
#print axioms raw19_chunk_evidence_3117

def raw19ChunkInput3138 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','8','H','I','J','Q','r','s','t','G','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_3138 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3138 raw19ChunkInput3138=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3138 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3138 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3138 [] raw19_chunk_checked_3138
#print axioms raw19_chunk_evidence_3138

def raw19ChunkInput3163 : List Char := ['O','D','M','N','O','P','w','G','H','I','J','K','0','1','L','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','I','J','K','0','1','2','3','4','e','d','f','g','H','S','8','s','r','R','Q','J','I','H','t','S','6','I','J','Q','s','t','H','S','6','t','s','Q','J','I','H','S','6','I','J','Q','s','t','H']
theorem raw19_chunk_checked_3163 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3163 raw19ChunkInput3163=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3163 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3163 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3163 [] raw19_chunk_checked_3163
#print axioms raw19_chunk_evidence_3163

end FullTurnCertificate
