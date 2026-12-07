import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput5017 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','G','H','I','J','K']
theorem raw19_chunk_checked_5017 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5017 raw19ChunkInput5017=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5017 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5017 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5017 [] raw19_chunk_checked_5017
#print axioms raw19_chunk_evidence_5017

def raw19ChunkInput5024 : List Char := ['O','F','H','I','J','K','0','1','2','3','4','5','6','l','p','q','r','O','F','H','I','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_5024 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5024 raw19ChunkInput5024=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5024 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5024 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5024 [] raw19_chunk_checked_5024
#print axioms raw19_chunk_evidence_5024

def raw19ChunkInput5031 : List Char := ['O','D','v','F','E','D','C','2','3','4','5','6','7','8','w','O','D','v','F','E','D','C','2','3','4','5','6','7','8','w']
theorem raw19_chunk_checked_5031 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5031 raw19ChunkInput5031=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5031 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5031 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5031 [] raw19_chunk_checked_5031
#print axioms raw19_chunk_evidence_5031

def raw19ChunkInput5038 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','S','4','J','Q','r','I']
theorem raw19_chunk_checked_5038 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5038 raw19ChunkInput5038=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5038 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5038 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5038 [] raw19_chunk_checked_5038
#print axioms raw19_chunk_evidence_5038

end FullTurnCertificate
