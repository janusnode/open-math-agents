import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput225 : List Char := ['D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','a','s','t','u','d','c','D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','a','Z','t','u','d','c']
theorem raw14_chunk_checked_225 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode225 raw14ChunkInput225=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_225 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode225 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput225 [] raw14_chunk_checked_225
#print axioms raw14_chunk_evidence_225

def raw14ChunkInput232 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g']
theorem raw14_chunk_checked_232 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode232 raw14ChunkInput232=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_232 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode232 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput232 [] raw14_chunk_checked_232
#print axioms raw14_chunk_evidence_232

def raw14ChunkInput239 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_239 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode239 raw14ChunkInput239=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_239 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode239 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput239 [] raw14_chunk_checked_239
#print axioms raw14_chunk_evidence_239

def raw14ChunkInput246 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_246 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode246 raw14ChunkInput246=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_246 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput246 [] raw14_chunk_checked_246
#print axioms raw14_chunk_evidence_246

end FullTurnCertificate
