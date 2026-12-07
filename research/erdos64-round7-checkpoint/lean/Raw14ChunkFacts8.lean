import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput253 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_253 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode253 raw14ChunkInput253=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_253 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode253 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput253 [] raw14_chunk_checked_253
#print axioms raw14_chunk_evidence_253

def raw14ChunkInput260 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_260 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode260 raw14ChunkInput260=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_260 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode260 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput260 [] raw14_chunk_checked_260
#print axioms raw14_chunk_evidence_260

def raw14ChunkInput267 : List Char := ['D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','h','v','u','t','s','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','h','A','B']
theorem raw14_chunk_checked_267 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode267 raw14ChunkInput267=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_267 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode267 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput267 [] raw14_chunk_checked_267
#print axioms raw14_chunk_evidence_267

def raw14ChunkInput274 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g']
theorem raw14_chunk_checked_274 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode274 raw14ChunkInput274=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_274 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode274 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput274 [] raw14_chunk_checked_274
#print axioms raw14_chunk_evidence_274

end FullTurnCertificate
