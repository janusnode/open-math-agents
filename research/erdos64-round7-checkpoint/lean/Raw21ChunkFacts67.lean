import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput330 : List Char := ['C','G','0','1','L','Q','R','i','j','k','w','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_330 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode330 raw21ChunkInput330=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_330 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode330 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput330 [] raw21_chunk_checked_330
#print axioms raw21_chunk_evidence_330

def raw21ChunkInput331 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j']
theorem raw21_chunk_checked_331 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode331 raw21ChunkInput331=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_331 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode331 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput331 [] raw21_chunk_checked_331
#print axioms raw21_chunk_evidence_331

def raw21ChunkInput332 : List Char := ['C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_332 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode332 raw21ChunkInput332=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_332 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode332 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput332 [] raw21_chunk_checked_332
#print axioms raw21_chunk_evidence_332

def raw21ChunkInput333 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_333 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode333 raw21ChunkInput333=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_333 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode333 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput333 [] raw21_chunk_checked_333
#print axioms raw21_chunk_evidence_333

end FullTurnCertificate
