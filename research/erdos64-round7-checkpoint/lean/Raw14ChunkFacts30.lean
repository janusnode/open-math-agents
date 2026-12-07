import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1230 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','w','e','d','c','b','J','K','C','G','0','1','2','3','a','Z','t','u','v','w','e','d','c','b','J','K','C','G','0','1','2','3','a','Z','Y','X','W','V','e','d','c','b','J','K']
theorem raw14_chunk_checked_1230 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1230 raw14ChunkInput1230=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1230 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1230 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1230 [] raw14_chunk_checked_1230
#print axioms raw14_chunk_evidence_1230

def raw14ChunkInput1237 : List Char := ['C','G','2','3','4','5','z','d','c','b','J','I','H','G','F','E','D','C','C','G','2','3','4','5','z','d','c','b','J','I','H','G','F','E','D','C']
theorem raw14_chunk_checked_1237 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1237 raw14ChunkInput1237=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1237 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1237 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1237 [] raw14_chunk_checked_1237
#print axioms raw14_chunk_evidence_1237

def raw14ChunkInput1242 : List Char := ['C','G','1','2','3','4','5','z','y','x','w','R','Q','P','O','N','M','L','C','G','0','1','L','M','U','V','W','X','Y','Z','t','Q','R','S','T','B']
theorem raw14_chunk_checked_1242 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1242 raw14ChunkInput1242=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1242 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1242 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1242 [] raw14_chunk_checked_1242
#print axioms raw14_chunk_evidence_1242

def raw14ChunkInput1248 : List Char := ['C','G','1','2','3','4','5','z','y','x','S','R','Q','P','O','N','M','L','C','G','0','1','L','M','U','V','W','X','Y','Z','t','Q','R','S','T','B']
theorem raw14_chunk_checked_1248 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1248 raw14ChunkInput1248=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1248 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1248 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1248 [] raw14_chunk_checked_1248
#print axioms raw14_chunk_evidence_1248

end FullTurnCertificate
