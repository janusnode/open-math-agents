import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3105 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_3105 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3105 raw20ChunkInput3105=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3105 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3105 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3105 [] raw20_chunk_checked_3105
#print axioms raw20_chunk_evidence_3105

def raw20ChunkInput3108 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_3108 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3108 raw20ChunkInput3108=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3108 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3108 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3108 [] raw20_chunk_checked_3108
#print axioms raw20_chunk_evidence_3108

def raw20ChunkInput3111 : List Char := ['O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6','O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3111 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3111 raw20ChunkInput3111=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3111 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3111 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3111 [] raw20_chunk_checked_3111
#print axioms raw20_chunk_evidence_3111

def raw20ChunkInput3114 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_3114 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3114 raw20ChunkInput3114=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3114 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3114 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3114 [] raw20_chunk_checked_3114
#print axioms raw20_chunk_evidence_3114

end FullTurnCertificate
