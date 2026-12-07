import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4064 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_4064 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4064 raw20ChunkInput4064=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4064 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4064 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4064 [] raw20_chunk_checked_4064
#print axioms raw20_chunk_evidence_4064

def raw20ChunkInput4067 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','w','R','S','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_4067 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4067 raw20ChunkInput4067=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4067 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4067 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4067 [] raw20_chunk_checked_4067
#print axioms raw20_chunk_evidence_4067

def raw20ChunkInput4070 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_4070 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4070 raw20ChunkInput4070=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4070 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4070 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4070 [] raw20_chunk_checked_4070
#print axioms raw20_chunk_evidence_4070

def raw20ChunkInput4075 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4075 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4075 raw20ChunkInput4075=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4075 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4075 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4075 [] raw20_chunk_checked_4075
#print axioms raw20_chunk_evidence_4075

end FullTurnCertificate
