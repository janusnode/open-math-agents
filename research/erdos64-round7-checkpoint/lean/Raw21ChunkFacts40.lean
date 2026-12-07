import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput182 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_182 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode182 raw21ChunkInput182=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_182 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode182 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput182 [] raw21_chunk_checked_182
#print axioms raw21_chunk_evidence_182

def raw21ChunkInput183 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_183 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode183 raw21ChunkInput183=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_183 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode183 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput183 [] raw21_chunk_checked_183
#print axioms raw21_chunk_evidence_183

def raw21ChunkInput184 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','k','j']
theorem raw21_chunk_checked_184 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode184 raw21ChunkInput184=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_184 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode184 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput184 [] raw21_chunk_checked_184
#print axioms raw21_chunk_evidence_184

def raw21ChunkInput185 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x']
theorem raw21_chunk_checked_185 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode185 raw21ChunkInput185=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_185 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode185 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput185 [] raw21_chunk_checked_185
#print axioms raw21_chunk_evidence_185

end FullTurnCertificate
