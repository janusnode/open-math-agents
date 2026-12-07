import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput181 : List Char := ['O','F','P','w','v','u','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','u','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_181 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode181 raw20ChunkInput181=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_181 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode181 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput181 [] raw20_chunk_checked_181
#print axioms raw20_chunk_evidence_181

def raw20ChunkInput184 : List Char := ['O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_184 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode184 raw20ChunkInput184=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_184 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode184 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput184 [] raw20_chunk_checked_184
#print axioms raw20_chunk_evidence_184

def raw20ChunkInput187 : List Char := ['O','H','l','p','q','r','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','r','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_187 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode187 raw20ChunkInput187=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_187 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode187 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput187 [] raw20_chunk_checked_187
#print axioms raw20_chunk_evidence_187

def raw20ChunkInput190 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_190 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode190 raw20ChunkInput190=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_190 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput190 [] raw20_chunk_checked_190
#print axioms raw20_chunk_evidence_190

end FullTurnCertificate
