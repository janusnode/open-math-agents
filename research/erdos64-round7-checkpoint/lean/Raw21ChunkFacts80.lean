import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput1974 : List Char := ['O','D','J','U','V','y','z','-','5','4','3','2','1','0','K','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','k','l','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','k','l','V']
theorem raw21_chunk_checked_1974 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1974 raw21ChunkInput1974=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1974 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1974 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1974 [] raw21_chunk_checked_1974
#print axioms raw21_chunk_evidence_1974

def raw21ChunkInput1999 : List Char := ['O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','l','k','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','l','k','j','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','l','m','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','l','m','n','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','m','l','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','m','n','X','Y','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','F','Z','a','A','B','0','1','2','3','4','h','s','k','j','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','k','l','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','s','t','u','X','Y','O','D','Z','Y','x','y','z','-','5','6','7','8','9','A','a','O','F','Z','a','A','B','0','1','2','3','4','h','g','m','l','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','g','m','n','X','Y','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','F','Z','a','A','B','0','1','2','3','4','h','g','k','j','X','Y','O','F','Z','a','A','B','0','1','2','3','4','h','g','k','l','X','Y','O','D','9','A','a','Z','Y','m','l','z','-','5','6','7','8','O','F','Z','a','A','B','0','1','2','3','4','h','g','t','u','X','Y','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','O','F','Z','a','A','B','0','1','2','3','4','h','g','t','u','X','Y','O','D','8','7','6','5','-','z','l','k','Y','Z','a','A','9','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','O','D','9','A','a','Z','Y','x','l','k','-','5','6','7','8','O','F','Z','a','A','B','0','1','2','3','4','h','g','t','u','X','Y']
theorem raw21_chunk_checked_1999 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1999 raw21ChunkInput1999=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1999 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1999 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1999 [] raw21_chunk_checked_1999
#print axioms raw21_chunk_evidence_1999

def raw21ChunkInput2038 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','n','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','m','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','m','n','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','h','s','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','m','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','m','n','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','h','g','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2038 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2038 raw21ChunkInput2038=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2038 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2038 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2038 [] raw21_chunk_checked_2038
#print axioms raw21_chunk_evidence_2038

def raw21ChunkInput2075 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','n','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','m','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','m','n','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','h','s','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','m','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','m','n','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','h','g','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2075 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2075 raw21ChunkInput2075=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2075 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2075 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2075 [] raw21_chunk_checked_2075
#print axioms raw21_chunk_evidence_2075

end FullTurnCertificate
