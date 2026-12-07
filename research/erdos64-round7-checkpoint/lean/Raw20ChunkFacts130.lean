import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3081 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_3081 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3081 raw20ChunkInput3081=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3081 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3081 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3081 [] raw20_chunk_checked_3081
#print axioms raw20_chunk_evidence_3081

def raw20ChunkInput3084 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_3084 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3084 raw20ChunkInput3084=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3084 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3084 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3084 [] raw20_chunk_checked_3084
#print axioms raw20_chunk_evidence_3084

def raw20ChunkInput3087 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3087 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3087 raw20ChunkInput3087=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3087 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3087 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3087 [] raw20_chunk_checked_3087
#print axioms raw20_chunk_evidence_3087

def raw20ChunkInput3090 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3090 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3090 raw20ChunkInput3090=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3090 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3090 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3090 [] raw20_chunk_checked_3090
#print axioms raw20_chunk_evidence_3090

end FullTurnCertificate
