import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1347 : List Char := ['C','G','3','4','5','6','7','8','9','A','B','T','S','R','u','t','s','a','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','R','S','T','B']
theorem raw14_chunk_checked_1347 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1347 raw14ChunkInput1347=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1347 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1347 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1347 [] raw14_chunk_checked_1347
#print axioms raw14_chunk_evidence_1347

def raw14ChunkInput1353 : List Char := ['C','G','0','1','L','M','N','O','P','y','z','5','6','7','8','9','A','B','C','G','0','1','L','M','N','O','P','y','z','5','6','7','8','9','A','B']
theorem raw14_chunk_checked_1353 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1353 raw14ChunkInput1353=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1353 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1353 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1353 [] raw14_chunk_checked_1353
#print axioms raw14_chunk_evidence_1353

def raw14ChunkInput1359 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','O','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','t','u','v','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','P','O','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','O','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','O','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','P','O','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','P','O','e','d','c','b','J','K']
theorem raw14_chunk_checked_1359 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1359 raw14ChunkInput1359=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1359 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1359 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1359 [] raw14_chunk_checked_1359
#print axioms raw14_chunk_evidence_1359

def raw14ChunkInput1385 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','O','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','t','u','v','O','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','Q','P','O','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','O','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','O','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','O','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','Q','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','O','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','Q','P','O','e','d','c','b','J','K']
theorem raw14_chunk_checked_1385 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode1385 raw14ChunkInput1385=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1385 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1385 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1385 [] raw14_chunk_checked_1385
#print axioms raw14_chunk_evidence_1385

end FullTurnCertificate
