import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4028 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_4028 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4028 raw20ChunkInput4028=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4028 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4028 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4028 [] raw20_chunk_checked_4028
#print axioms raw20_chunk_evidence_4028

def raw20ChunkInput4031 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4031 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4031 raw20ChunkInput4031=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4031 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4031 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4031 [] raw20_chunk_checked_4031
#print axioms raw20_chunk_evidence_4031

def raw20ChunkInput4034 : List Char := ['O','D','Q','R','S','t','Y','X','D','C','2','1','0','K','J','O','D','w','R','S','t','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_4034 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4034 raw20ChunkInput4034=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4034 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4034 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4034 [] raw20_chunk_checked_4034
#print axioms raw20_chunk_evidence_4034

def raw20ChunkInput4037 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_4037 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4037 raw20ChunkInput4037=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4037 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4037 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4037 [] raw20_chunk_checked_4037
#print axioms raw20_chunk_evidence_4037

end FullTurnCertificate
