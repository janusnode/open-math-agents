import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput210 : List Char := ['C','G','0','1','L','M','N','o','n','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_210 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode210 raw21ChunkInput210=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_210 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode210 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput210 [] raw21_chunk_checked_210
#print axioms raw21_chunk_evidence_210

def raw21ChunkInput211 : List Char := ['C','G','0','1','L','M','N','o','n','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_211 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode211 raw21ChunkInput211=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_211 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput211 [] raw21_chunk_checked_211
#print axioms raw21_chunk_evidence_211

def raw21ChunkInput212 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_212 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode212 raw21ChunkInput212=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_212 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode212 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput212 [] raw21_chunk_checked_212
#print axioms raw21_chunk_evidence_212

def raw21ChunkInput213 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j']
theorem raw21_chunk_checked_213 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode213 raw21ChunkInput213=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_213 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode213 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput213 [] raw21_chunk_checked_213
#print axioms raw21_chunk_evidence_213

end FullTurnCertificate
