import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3069 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3069 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3069 raw20ChunkInput3069=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3069 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3069 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3069 [] raw20_chunk_checked_3069
#print axioms raw20_chunk_evidence_3069

def raw20ChunkInput3072 : List Char := ['O','D','w','v','u','t','Y','X','D','C','2','3','4','5','6','O','D','w','v','u','t','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3072 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3072 raw20ChunkInput3072=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3072 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3072 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3072 [] raw20_chunk_checked_3072
#print axioms raw20_chunk_evidence_3072

def raw20ChunkInput3075 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3075 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3075 raw20ChunkInput3075=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3075 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3075 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3075 [] raw20_chunk_checked_3075
#print axioms raw20_chunk_evidence_3075

def raw20ChunkInput3078 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C']
theorem raw20_chunk_checked_3078 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3078 raw20ChunkInput3078=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3078 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3078 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3078 [] raw20_chunk_checked_3078
#print axioms raw20_chunk_evidence_3078

end FullTurnCertificate
