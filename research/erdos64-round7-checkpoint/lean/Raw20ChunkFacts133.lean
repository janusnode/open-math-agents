import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3117 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3117 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3117 raw20ChunkInput3117=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3117 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3117 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3117 [] raw20_chunk_checked_3117
#print axioms raw20_chunk_evidence_3117

def raw20ChunkInput3120 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3120 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3120 raw20ChunkInput3120=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3120 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3120 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3120 [] raw20_chunk_checked_3120
#print axioms raw20_chunk_evidence_3120

def raw20ChunkInput3123 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3123 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3123 raw20ChunkInput3123=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3123 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3123 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3123 [] raw20_chunk_checked_3123
#print axioms raw20_chunk_evidence_3123

def raw20ChunkInput3126 : List Char := ['C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3126 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3126 raw20ChunkInput3126=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3126 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3126 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3126 [] raw20_chunk_checked_3126
#print axioms raw20_chunk_evidence_3126

end FullTurnCertificate
