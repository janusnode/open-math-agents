import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1534 : List Char := ['C','W','0','1','2','3','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','B','A','9','8','7','6','5','z','y','x','I','J','K','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','H','I','J','K']
theorem raw14_chunk_checked_1534 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1534 raw14ChunkInput1534=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1534 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1534 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1534 [] raw14_chunk_checked_1534
#print axioms raw14_chunk_evidence_1534

def raw14ChunkInput1541 : List Char := ['C','G','0','B','A','9','8','7','6','5','z','y','x','G','H','I','J','K','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','H','I','J','K','C','G','0','1','2','3','a','s','t','u','H','G','P','Q','R','S','T','B','C','G','0','1','2','3','a','Z','t','u','H','G','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1541 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1541 raw14ChunkInput1541=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1541 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1541 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1541 [] raw14_chunk_checked_1541
#print axioms raw14_chunk_evidence_1541

def raw14ChunkInput1554 : List Char := ['C','G','4','5','z','y','H','G','F','E','D','i','j','k','l','m','n','o','C','G','4','5','z','y','H','G','F','E','D','i','j','k','l','m','n','o','C','G','0','1','2','3','4','5','z','y','H','G','P','Q','R','S','T','B','C','G','0','1','2','3','4','5','z','y','H','G','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1554 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1554 raw14ChunkInput1554=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1554 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1554 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1554 [] raw14_chunk_checked_1554
#print axioms raw14_chunk_evidence_1554

def raw14ChunkInput1567 : List Char := ['C','G','4','5','z','y','H','G','F','E','D','i','j','k','l','m','n','o','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','I','J','K']
theorem raw14_chunk_checked_1567 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1567 raw14ChunkInput1567=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1567 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1567 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1567 [] raw14_chunk_checked_1567
#print axioms raw14_chunk_evidence_1567

end FullTurnCertificate
