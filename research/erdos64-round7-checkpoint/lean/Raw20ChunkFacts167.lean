import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3958 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3958 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3958 raw20ChunkInput3958=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3958 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3958 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3958 [] raw20_chunk_checked_3958
#print axioms raw20_chunk_evidence_3958

def raw20ChunkInput3960 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3960 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3960 raw20ChunkInput3960=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3960 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3960 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3960 [] raw20_chunk_checked_3960
#print axioms raw20_chunk_evidence_3960

def raw20ChunkInput3962 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3962 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3962 raw20ChunkInput3962=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3962 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3962 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3962 [] raw20_chunk_checked_3962
#print axioms raw20_chunk_evidence_3962

def raw20ChunkInput3965 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3965 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3965 raw20ChunkInput3965=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3965 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3965 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3965 [] raw20_chunk_checked_3965
#print axioms raw20_chunk_evidence_3965

end FullTurnCertificate
