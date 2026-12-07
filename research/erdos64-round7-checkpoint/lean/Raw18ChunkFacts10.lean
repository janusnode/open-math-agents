import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput326 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','t','s','r','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_326 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode326 raw18ChunkInput326=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_326 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode326 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput326 [] raw18_chunk_checked_326
#print axioms raw18_chunk_evidence_326

def raw18ChunkInput332 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','t','s','r','X','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V']
theorem raw18_chunk_checked_332 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode332 raw18ChunkInput332=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_332 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode332 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput332 [] raw18_chunk_checked_332
#print axioms raw18_chunk_evidence_332

def raw18ChunkInput338 : List Char := ['C','G','0','1','L','Q','R','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_338 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode338 raw18ChunkInput338=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_338 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode338 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput338 [] raw18_chunk_checked_338
#print axioms raw18_chunk_evidence_338

def raw18ChunkInput344 : List Char := ['C','G','0','1','L','Q','R','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_344 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode344 raw18ChunkInput344=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_344 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode344 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput344 [] raw18_chunk_checked_344
#print axioms raw18_chunk_evidence_344

end FullTurnCertificate
