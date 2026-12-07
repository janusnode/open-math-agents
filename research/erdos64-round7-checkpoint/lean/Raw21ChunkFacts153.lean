import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4162 : List Char := ['C','G','0','B','A','9','8','7','6','5','-','z','y','x','H','I','J','K','C','G','0','B','A','9','8','7','6','5','-','z','y','x','H','I','J','K']
theorem raw21_chunk_checked_4162 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4162 raw21ChunkInput4162=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4162 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4162 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4162 [] raw21_chunk_checked_4162
#print axioms raw21_chunk_evidence_4162

def raw21ChunkInput4175 : List Char := []
theorem raw21_chunk_checked_4175 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4175 raw21ChunkInput4175=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4175 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4175 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4175 [] raw21_chunk_checked_4175
#print axioms raw21_chunk_evidence_4175

def raw21ChunkInput4180 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','F','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','x','F','G','H','I','J','K']
theorem raw21_chunk_checked_4180 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4180 raw21ChunkInput4180=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4180 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4180 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4180 [] raw21_chunk_checked_4180
#print axioms raw21_chunk_evidence_4180

def raw21ChunkInput4190 : List Char := ['O','D','I','J','K','0','1','2','3','4','h','s','t','u','H','O','D','2','C','D','E','F','G','H','u','t','g','h','4','3']
theorem raw21_chunk_checked_4190 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4190 raw21ChunkInput4190=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4190 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4190 [] raw21_chunk_checked_4190
#print axioms raw21_chunk_evidence_4190

end FullTurnCertificate
