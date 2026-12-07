import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4620 : List Char := ['C','G','0','1','2','C','D','b','c','x','y','z','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','k','j','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4620 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode4620 raw21ChunkInput4620=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4620 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode4620 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4620 [] raw21_chunk_checked_4620
#print axioms raw21_chunk_evidence_4620

def raw21ChunkInput4623 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','n','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','n','W','V','U','J','K','S','A','y','x','w','o','N','O','P','7','6','z','O','D','o','N','M','L','1','2','3','4','h','X','W','m','n','O','D','o','N','M','L','1','2','3','4','h','X','W','m','n','C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','X','W','k','j','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','X','W','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','u','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','u','W','X','Y','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','X','W','u','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','X','W','u','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','v','u','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','v','u','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','Q','R','i','j','v','u','W','X','Y','Z','a','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','X','W','u','v','C','G','0','1','L','Q','R','i','j','k','w','v','u','W','V','U','J','K','C','G','0','1','L','Q','R','i','w','v','u','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4623 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4623 raw21ChunkInput4623=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4623 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4623 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4623 [] raw21_chunk_checked_4623
#print axioms raw21_chunk_evidence_4623

def raw21ChunkInput4661 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','m','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','m','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','X','W','V','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','i','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','v','V','U','J','K']
theorem raw21_chunk_checked_4661 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4661 raw21ChunkInput4661=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4661 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4661 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4661 [] raw21_chunk_checked_4661
#print axioms raw21_chunk_evidence_4661

def raw21ChunkInput4680 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','n','Y','Z','a','A','B','C','G','0','1','L','Q','R','i','j','k','l','m','n','Y','Z','a','A','B','S','A','y','x','w','o','N','O','P','7','6','z','O','D','o','N','M','L','1','2','3','4','h','X','Y','m','n','O','D','o','N','M','L','1','2','3','4','h','X','Y','m','n','C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','X','Y','k','j','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','X','Y','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','u','Y','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','u','Y','X','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','u','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','v','u','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','l','v','u','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','Q','R','i','j','v','u','Y','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','v','C','G','0','1','L','Q','R','i','j','k','w','v','u','Y','Z','a','A','B','C','G','0','1','L','Q','R','i','w','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_4680 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4680 raw21ChunkInput4680=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4680 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4680 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4680 [] raw21_chunk_checked_4680
#print axioms raw21_chunk_evidence_4680

end FullTurnCertificate
