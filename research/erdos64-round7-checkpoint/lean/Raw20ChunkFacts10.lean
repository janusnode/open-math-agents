import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput133 : List Char := ['O','F','P','w','v','u','t','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','u','t','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_133 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode133 raw20ChunkInput133=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_133 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode133 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput133 [] raw20_chunk_checked_133
#print axioms raw20_chunk_evidence_133

def raw20ChunkInput136 : List Char := ['O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','u','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_136 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode136 raw20ChunkInput136=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_136 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode136 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput136 [] raw20_chunk_checked_136
#print axioms raw20_chunk_evidence_136

def raw20ChunkInput139 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_139 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode139 raw20ChunkInput139=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_139 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode139 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput139 [] raw20_chunk_checked_139
#print axioms raw20_chunk_evidence_139

def raw20ChunkInput142 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_142 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode142 raw20ChunkInput142=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_142 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode142 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput142 [] raw20_chunk_checked_142
#print axioms raw20_chunk_evidence_142

end FullTurnCertificate
