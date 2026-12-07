import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3057 : List Char := ['O','F','v','u','t','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','u','t','a','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3057 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3057 raw20ChunkInput3057=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3057 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3057 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3057 [] raw20_chunk_checked_3057
#print axioms raw20_chunk_evidence_3057

def raw20ChunkInput3060 : List Char := ['O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6','O','D','w','v','u','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3060 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3060 raw20ChunkInput3060=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3060 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3060 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3060 [] raw20_chunk_checked_3060
#print axioms raw20_chunk_evidence_3060

def raw20ChunkInput3063 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3063 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3063 raw20ChunkInput3063=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3063 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3063 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3063 [] raw20_chunk_checked_3063
#print axioms raw20_chunk_evidence_3063

def raw20ChunkInput3066 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_3066 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3066 raw20ChunkInput3066=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3066 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3066 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3066 [] raw20_chunk_checked_3066
#print axioms raw20_chunk_evidence_3066

end FullTurnCertificate
