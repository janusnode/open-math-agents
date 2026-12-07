import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput218 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_218 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode218 raw21ChunkInput218=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_218 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode218 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput218 [] raw21_chunk_checked_218
#print axioms raw21_chunk_evidence_218

def raw21ChunkInput219 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_219 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode219 raw21ChunkInput219=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_219 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode219 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput219 [] raw21_chunk_checked_219
#print axioms raw21_chunk_evidence_219

def raw21ChunkInput220 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_220 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode220 raw21ChunkInput220=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_220 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode220 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput220 [] raw21_chunk_checked_220
#print axioms raw21_chunk_evidence_220

def raw21ChunkInput221 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_221 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode221 raw21ChunkInput221=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_221 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode221 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput221 [] raw21_chunk_checked_221
#print axioms raw21_chunk_evidence_221

end FullTurnCertificate
