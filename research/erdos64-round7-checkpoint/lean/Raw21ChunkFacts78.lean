import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput1730 : List Char := ['C','W','0','1','2','3','4','h','s','t','u','a','A','9','8','7','P','O','N','o','n','m','l','k','j','i','R','S','T','G','H','I','J','K','C','G','0','B','A','a','u','k','j','i','R','S','T','G','H','I','J','K','C','G','2','3','4','h','l','k','j','i','R','S','T','G','F','E','D','C','C','G','0','B','A','a','l','k','j','i','R','S','T','G','H','I','J','K','C','G','0','B','A','a','l','k','j','i','R','S','T','G','H','I','J','K','C','G','0','1','L','M','N','o','n','m','Z','Y','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','Z','Y','X','W','V','U','J','K','O','D','O','P','7','8','9','A','a','Z','l','m','n','o','N','C','G','0','1','L','Q','R','i','j','k','Z','Y','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','Z','Y','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','x','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','a','A','B']
theorem raw21_chunk_checked_1730 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1730 raw21ChunkInput1730=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1730 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1730 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1730 [] raw21_chunk_checked_1730
#print axioms raw21_chunk_evidence_1730

def raw21ChunkInput1757 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_1757 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1757 raw21ChunkInput1757=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1757 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1757 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1757 [] raw21_chunk_checked_1757
#print axioms raw21_chunk_evidence_1757

def raw21ChunkInput1774 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','l','k','u','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','m','l','Z','O','D','a','A','B','0','1','2','3','4','h','s','l','k','Z','O','D','a','A','B','0','1','2','3','4','h','s','l','m','Z','O','D','a','A','B','0','1','2','3','4','h','s','k','l','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','Z','Y','x','y','z','-','5','6','7','8','9','A','a','O','D','a','A','B','0','1','2','3','4','h','g','m','l','Z','O','D','a','A','B','0','1','2','3','4','h','g','l','k','Z','O','D','a','A','B','0','1','2','3','4','h','g','l','m','Z','O','D','a','A','B','0','1','2','3','4','h','g','k','l','Z','O','D','9','A','a','Z','Y','m','l','z','-','5','6','7','8','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','8','7','6','5','-','z','l','k','Y','Z','a','A','9','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','9','A','a','Z','Y','x','l','k','-','5','6','7','8','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z']
theorem raw21_chunk_checked_1774 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1774 raw21ChunkInput1774=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1774 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1774 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1774 [] raw21_chunk_checked_1774
#print axioms raw21_chunk_evidence_1774

def raw21ChunkInput1807 : List Char := ['O','D','Z','Y','X','y','z','-','5','6','7','8','9','A','a','O','D','a','A','B','0','1','2','3','4','h','l','k','u','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','m','l','Z','O','D','a','A','B','0','1','2','3','4','h','s','l','k','Z','O','D','a','A','B','0','1','2','3','4','h','s','l','m','Z','O','D','a','A','B','0','1','2','3','4','h','s','k','l','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','g','m','l','Z','O','D','a','A','B','0','1','2','3','4','h','g','l','k','Z','O','D','a','A','B','0','1','2','3','4','h','g','l','m','Z','O','D','a','A','B','0','1','2','3','4','h','g','k','l','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','u','Z']
theorem raw21_chunk_checked_1807 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1807 raw21ChunkInput1807=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1807 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1807 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1807 [] raw21_chunk_checked_1807
#print axioms raw21_chunk_evidence_1807

end FullTurnCertificate
