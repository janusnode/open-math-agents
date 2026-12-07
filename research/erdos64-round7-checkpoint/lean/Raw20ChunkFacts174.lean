import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4040 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','t','X','D','C']
theorem raw20_chunk_checked_4040 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4040 raw20ChunkInput4040=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4040 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4040 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4040 [] raw20_chunk_checked_4040
#print axioms raw20_chunk_evidence_4040

def raw20ChunkInput4043 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4043 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4043 raw20ChunkInput4043=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4043 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4043 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4043 [] raw20_chunk_checked_4043
#print axioms raw20_chunk_evidence_4043

def raw20ChunkInput4046 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4046 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4046 raw20ChunkInput4046=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4046 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4046 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4046 [] raw20_chunk_checked_4046
#print axioms raw20_chunk_evidence_4046

def raw20ChunkInput4049 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_4049 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4049 raw20ChunkInput4049=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4049 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4049 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4049 [] raw20_chunk_checked_4049
#print axioms raw20_chunk_evidence_4049

end FullTurnCertificate
