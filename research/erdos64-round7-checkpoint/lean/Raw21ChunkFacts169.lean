import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4571 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j']
theorem raw21_chunk_checked_4571 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4571 raw21ChunkInput4571=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4571 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4571 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4571 [] raw21_chunk_checked_4571
#print axioms raw21_chunk_evidence_4571

def raw21ChunkInput4572 : List Char := ['C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_4572 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4572 raw21ChunkInput4572=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4572 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4572 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4572 [] raw21_chunk_checked_4572
#print axioms raw21_chunk_evidence_4572

def raw21ChunkInput4573 : List Char := ['C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_4573 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4573 raw21ChunkInput4573=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4573 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4573 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4573 [] raw21_chunk_checked_4573
#print axioms raw21_chunk_evidence_4573

def raw21ChunkInput4574 : List Char := ['C','W','0','1','2','C','D','b','c','d','e','f','g','t','u','v','w','x','y','z','6','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','m','n','o','N','M','L','C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L','C','G','1','2','3','4','5','6','z','y','x','w','v','n','o','N','M','L','S','A','y','x','w','o','N','O','P','7','6','z','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','1','2','3','4','5','6','z','y','x','w','v','j','i','R','Q','L','C','G','0','1','L','Q','R','i','w','x','y','z','6','7','8','9','A','B','C','G','1','2','C','D','b','c','d','e','f','g','k','j','i','R','Q','L','C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L','C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L','C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L','S','A','7','P','O','N','o','w','x','y','z','6','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','L','Q','R','i','w','x','y','z','6','7','8','9','A','B','C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L','C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L','C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','1','2','3','4','h','g','t','u','k','l','m','n','o','N','M','L','C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','2','3','4','5','6','z','y','i','R','S','T','G','F','E','D','C','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','u','v','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_4574 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode4574 raw21ChunkInput4574=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4574 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode4574 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4574 [] raw21_chunk_checked_4574
#print axioms raw21_chunk_evidence_4574

end FullTurnCertificate
