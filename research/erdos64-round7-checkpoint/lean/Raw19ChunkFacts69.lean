import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput5238 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','6','I','J','Q','r','s','H']
theorem raw19_chunk_checked_5238 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5238 raw19ChunkInput5238=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5238 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5238 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5238 [] raw19_chunk_checked_5238
#print axioms raw19_chunk_evidence_5238

def raw19ChunkInput5249 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','4','E','D','Y','t','S','4','E','D','Y','t','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','4','D','E','t','Y','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','4','D','E','t','Y','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','S','4','D','E','t','Y','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','4','D','Y','t','E','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','O','D','2','C','D','E','t','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','E','t','s','U','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_5249 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5249 raw19ChunkInput5249=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5249 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5249 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5249 [] raw19_chunk_checked_5249
#print axioms raw19_chunk_evidence_5249

def raw19ChunkInput5330 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','S','8','H','I','J','Q','r','s','t','G','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_5330 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5330 raw19ChunkInput5330=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5330 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5330 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5330 [] raw19_chunk_checked_5330
#print axioms raw19_chunk_evidence_5330

def raw19ChunkInput5355 : List Char := []
theorem raw19_chunk_checked_5355 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport1
      raw19ChunkPlan1 raw19ChunkNode5355 raw19ChunkInput5355=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5355 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode5355 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5355 [] raw19_chunk_checked_5355
#print axioms raw19_chunk_evidence_5355

end FullTurnCertificate
