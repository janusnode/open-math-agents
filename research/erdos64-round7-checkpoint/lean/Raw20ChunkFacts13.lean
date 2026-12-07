import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput169 : List Char := ['O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_169 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode169 raw20ChunkInput169=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_169 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode169 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput169 [] raw20_chunk_checked_169
#print axioms raw20_chunk_evidence_169

def raw20ChunkInput172 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_172 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode172 raw20ChunkInput172=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_172 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode172 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput172 [] raw20_chunk_checked_172
#print axioms raw20_chunk_evidence_172

def raw20ChunkInput175 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_175 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode175 raw20ChunkInput175=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_175 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode175 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput175 [] raw20_chunk_checked_175
#print axioms raw20_chunk_evidence_175

def raw20ChunkInput178 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3']
theorem raw20_chunk_checked_178 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode178 raw20ChunkInput178=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_178 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode178 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput178 [] raw20_chunk_checked_178
#print axioms raw20_chunk_evidence_178

end FullTurnCertificate
