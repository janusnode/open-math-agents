import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4052 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_4052 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4052 raw20ChunkInput4052=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4052 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4052 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4052 [] raw20_chunk_checked_4052
#print axioms raw20_chunk_evidence_4052

def raw20ChunkInput4055 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_4055 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4055 raw20ChunkInput4055=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4055 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4055 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4055 [] raw20_chunk_checked_4055
#print axioms raw20_chunk_evidence_4055

def raw20ChunkInput4058 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','w','R','S','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_4058 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4058 raw20ChunkInput4058=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4058 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4058 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4058 [] raw20_chunk_checked_4058
#print axioms raw20_chunk_evidence_4058

def raw20ChunkInput4061 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_4061 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4061 raw20ChunkInput4061=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4061 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4061 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4061 [] raw20_chunk_checked_4061
#print axioms raw20_chunk_evidence_4061

end FullTurnCertificate
