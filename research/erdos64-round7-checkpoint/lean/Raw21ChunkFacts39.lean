import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput178 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','W','m','n']
theorem raw21_chunk_checked_178 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode178 raw21ChunkInput178=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_178 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode178 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput178 [] raw21_chunk_checked_178
#print axioms raw21_chunk_evidence_178

def raw21ChunkInput179 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','W','m','n']
theorem raw21_chunk_checked_179 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode179 raw21ChunkInput179=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_179 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode179 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput179 [] raw21_chunk_checked_179
#print axioms raw21_chunk_evidence_179

def raw21ChunkInput180 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_180 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode180 raw21ChunkInput180=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_180 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode180 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput180 [] raw21_chunk_checked_180
#print axioms raw21_chunk_evidence_180

def raw21ChunkInput181 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_181 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode181 raw21ChunkInput181=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_181 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode181 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput181 [] raw21_chunk_checked_181
#print axioms raw21_chunk_evidence_181

end FullTurnCertificate
