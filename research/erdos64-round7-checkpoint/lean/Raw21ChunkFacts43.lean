import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput194 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','W','u','n']
theorem raw21_chunk_checked_194 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode194 raw21ChunkInput194=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_194 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode194 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput194 [] raw21_chunk_checked_194
#print axioms raw21_chunk_evidence_194

def raw21ChunkInput195 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_195 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode195 raw21ChunkInput195=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_195 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode195 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput195 [] raw21_chunk_checked_195
#print axioms raw21_chunk_evidence_195

def raw21ChunkInput196 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_196 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode196 raw21ChunkInput196=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_196 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode196 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput196 [] raw21_chunk_checked_196
#print axioms raw21_chunk_evidence_196

def raw21ChunkInput197 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_197 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode197 raw21ChunkInput197=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_197 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode197 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput197 [] raw21_chunk_checked_197
#print axioms raw21_chunk_evidence_197

end FullTurnCertificate
