import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4948 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','m','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','m','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','s','W','V','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','i','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','m','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','m','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','g','W','V','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','i','j','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','l','k','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','v','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','v','V','U','J','K']
theorem raw21_chunk_checked_4948 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4948 raw21ChunkInput4948=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4948 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4948 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4948 [] raw21_chunk_checked_4948
#print axioms raw21_chunk_evidence_4948

def raw21ChunkInput4983 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','w','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','k','l','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','j','k','l','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','j','k','w','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K']
theorem raw21_chunk_checked_4983 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4983 raw21ChunkInput4983=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4983 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4983 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4983 [] raw21_chunk_checked_4983
#print axioms raw21_chunk_evidence_4983

def raw21ChunkInput4996 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','s','W','X','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','s','W','X','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','B','A','9','8','7','6','5','4','h','s','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','W','X','v','C','G','0','1','L','Q','R','i','j','k','w','v','X','W','V','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','g','W','X','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','g','W','X','j','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','W','X','v','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K']
theorem raw21_chunk_checked_4996 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4996 raw21ChunkInput4996=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4996 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4996 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4996 [] raw21_chunk_checked_4996
#print axioms raw21_chunk_evidence_4996

def raw21ChunkInput5041 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B']
theorem raw21_chunk_checked_5041 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5041 raw21ChunkInput5041=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5041 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5041 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5041 [] raw21_chunk_checked_5041
#print axioms raw21_chunk_evidence_5041

end FullTurnCertificate
