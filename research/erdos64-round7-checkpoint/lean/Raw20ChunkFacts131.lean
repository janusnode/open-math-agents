import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3093 : List Char := ['S','8','6','5','4','3','e','u','v','w','S','8','6','5','4','3','e','u','v','w']
theorem raw20_chunk_checked_3093 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3093 raw20ChunkInput3093=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3093 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3093 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3093 [] raw20_chunk_checked_3093
#print axioms raw20_chunk_evidence_3093

def raw20ChunkInput3096 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_3096 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3096 raw20ChunkInput3096=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3096 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3096 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3096 [] raw20_chunk_checked_3096
#print axioms raw20_chunk_evidence_3096

def raw20ChunkInput3099 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3099 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3099 raw20ChunkInput3099=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3099 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3099 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3099 [] raw20_chunk_checked_3099
#print axioms raw20_chunk_evidence_3099

def raw20ChunkInput3102 : List Char := ['O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6','O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3102 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3102 raw20ChunkInput3102=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3102 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3102 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3102 [] raw20_chunk_checked_3102
#print axioms raw20_chunk_evidence_3102

end FullTurnCertificate
