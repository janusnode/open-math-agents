import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3968 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3968 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3968 raw20ChunkInput3968=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3968 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3968 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3968 [] raw20_chunk_checked_3968
#print axioms raw20_chunk_evidence_3968

def raw20ChunkInput3971 : List Char := ['S','A','w','6','5','4','3','e','d','t','S','R','S','A','w','6','5','4','3','e','d','t','S','R']
theorem raw20_chunk_checked_3971 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3971 raw20ChunkInput3971=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3971 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3971 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3971 [] raw20_chunk_checked_3971
#print axioms raw20_chunk_evidence_3971

def raw20ChunkInput3974 : List Char := ['O','F','R','S','t','s','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','t','s','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3974 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3974 raw20ChunkInput3974=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3974 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3974 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3974 [] raw20_chunk_checked_3974
#print axioms raw20_chunk_evidence_3974

def raw20ChunkInput3977 : List Char := ['O','D','w','R','S','t','Y','X','D','C','2','3','4','5','6','O','D','w','R','S','t','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3977 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3977 raw20ChunkInput3977=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3977 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3977 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3977 [] raw20_chunk_checked_3977
#print axioms raw20_chunk_evidence_3977

end FullTurnCertificate
