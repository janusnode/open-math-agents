import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1455 : List Char := ['C','G','1','2','3','a','s','t','u','v','S','R','Q','P','O','N','M','L','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','S','T','B']
theorem raw14_chunk_checked_1455 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1455 raw14ChunkInput1455=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1455 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1455 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1455 [] raw14_chunk_checked_1455
#print axioms raw14_chunk_evidence_1455

def raw14ChunkInput1461 : List Char := ['C','G','0','1','L','M','N','O','P','Q','z','5','6','7','8','9','A','B','C','G','0','1','L','M','N','O','P','Q','z','5','6','7','8','9','A','B']
theorem raw14_chunk_checked_1461 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1461 raw14ChunkInput1461=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1461 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1461 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1461 [] raw14_chunk_checked_1461
#print axioms raw14_chunk_evidence_1461

def raw14ChunkInput1467 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','w','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','t','u','v','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','Q','P','w','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','w','v','d','c','b','J','K','C','G','0','1','2','3','a','s','e','d','c','w','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','e','d','c','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','Q','P','w','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','w','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g','C','G','0','1','2','3','a','s','t','d','c','w','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','t','d','c','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','Q','P','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1467 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1467 raw14ChunkInput1467=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1467 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1467 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1467 [] raw14_chunk_checked_1467
#print axioms raw14_chunk_evidence_1467

def raw14ChunkInput1523 : List Char := ['C','G','0','1','L','M','N','O','P','Q','z','5','6','7','8','9','A','B','C','G','0','1','L','M','N','O','P','Q','z','5','6','7','8','9','A','B','C','G','0','1','2','3','4','5','z','Q','R','w','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','R','w','v','d','c','b','J','K']
theorem raw14_chunk_checked_1523 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1523 raw14ChunkInput1523=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1523 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1523 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1523 [] raw14_chunk_checked_1523
#print axioms raw14_chunk_evidence_1523

end FullTurnCertificate
