import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput61 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','d','e','3']
theorem raw20_chunk_checked_61 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode61 raw20ChunkInput61=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_61 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode61 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput61 [] raw20_chunk_checked_61
#print axioms raw20_chunk_evidence_61

def raw20ChunkInput64 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_64 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode64 raw20ChunkInput64=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_64 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode64 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput64 [] raw20_chunk_checked_64
#print axioms raw20_chunk_evidence_64

def raw20ChunkInput67 : List Char := ['O','F','P','w','v','u','t','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','u','t','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_67 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode67 raw20ChunkInput67=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_67 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode67 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput67 [] raw20_chunk_checked_67
#print axioms raw20_chunk_evidence_67

def raw20ChunkInput70 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_70 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode70 raw20ChunkInput70=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_70 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode70 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput70 [] raw20_chunk_checked_70
#print axioms raw20_chunk_evidence_70

end FullTurnCertificate
