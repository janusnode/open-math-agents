import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput145 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','X','D','C']
theorem raw20_chunk_checked_145 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode145 raw20ChunkInput145=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_145 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode145 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput145 [] raw20_chunk_checked_145
#print axioms raw20_chunk_evidence_145

def raw20ChunkInput148 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_148 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode148 raw20ChunkInput148=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_148 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode148 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput148 [] raw20_chunk_checked_148
#print axioms raw20_chunk_evidence_148

def raw20ChunkInput151 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_151 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode151 raw20ChunkInput151=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_151 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode151 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput151 [] raw20_chunk_checked_151
#print axioms raw20_chunk_evidence_151

def raw20ChunkInput154 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_154 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode154 raw20ChunkInput154=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_154 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode154 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput154 [] raw20_chunk_checked_154
#print axioms raw20_chunk_evidence_154

end FullTurnCertificate
