import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput121 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_121 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode121 raw20ChunkInput121=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_121 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode121 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput121 [] raw20_chunk_checked_121
#print axioms raw20_chunk_evidence_121

def raw20ChunkInput124 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_124 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode124 raw20ChunkInput124=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_124 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode124 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput124 [] raw20_chunk_checked_124
#print axioms raw20_chunk_evidence_124

def raw20ChunkInput127 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_127 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode127 raw20ChunkInput127=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_127 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode127 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput127 [] raw20_chunk_checked_127
#print axioms raw20_chunk_evidence_127

def raw20ChunkInput130 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3']
theorem raw20_chunk_checked_130 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode130 raw20ChunkInput130=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_130 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode130 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput130 [] raw20_chunk_checked_130
#print axioms raw20_chunk_evidence_130

end FullTurnCertificate
