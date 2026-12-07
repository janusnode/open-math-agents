import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1411 : List Char := ['O','D','N','O','P','Q','y','z','5','4','3','2','1','L','M','O','D','S','T','B','0','1','2','3','4','5','z','y','Q','R','O','D','S','T','B','0','1','2','3','4','5','z','y','Q','R','O','D','S','T','B','0','1','2','3','4','5','z','y','Q','R','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_1411 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1411 raw14ChunkInput1411=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1411 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1411 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1411 [] raw14_chunk_checked_1411
#print axioms raw14_chunk_evidence_1411

def raw14ChunkInput1427 : List Char := ['C','G','M','N','O','P','Q','v','u','t','s','a','Z','Y','X','W','V','U','C','W','0','1','L','M','N','O','P','Q','R','y','z','5','4','3','2','C','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','R','Q','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','R','Q','v','d','c','b','J','K']
theorem raw14_chunk_checked_1427 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1427 raw14ChunkInput1427=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1427 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1427 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1427 [] raw14_chunk_checked_1427
#print axioms raw14_chunk_evidence_1427

def raw14ChunkInput1438 : List Char := ['C','G','0','1','L','M','N','O','P','y','z','5','6','7','8','9','A','B','C','G','0','1','L','M','N','O','P','y','z','5','6','7','8','9','A','B','C','G','0','1','2','3','4','5','z','y','P','Q','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','Q','v','d','c','b','J','K']
theorem raw14_chunk_checked_1438 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1438 raw14ChunkInput1438=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1438 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1438 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1438 [] raw14_chunk_checked_1438
#print axioms raw14_chunk_evidence_1438

def raw14ChunkInput1449 : List Char := ['O','D','N','O','P','Q','y','z','5','4','3','2','1','L','M','O','D','3','4','5','z','y','Q','R','S','T','B','0','1','2']
theorem raw14_chunk_checked_1449 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1449 raw14ChunkInput1449=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1449 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1449 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1449 [] raw14_chunk_checked_1449
#print axioms raw14_chunk_evidence_1449

end FullTurnCertificate
