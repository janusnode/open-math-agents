import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4718 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','m','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','m','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','Z','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','i','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','v','Z','a','A','B']
theorem raw21_chunk_checked_4718 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4718 raw21ChunkInput4718=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4718 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4718 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4718 [] raw21_chunk_checked_4718
#print axioms raw21_chunk_evidence_4718

def raw21ChunkInput4737 : List Char := ['C','W','0','1','2','3','4','h','s','Y','Z','a','A','9','8','7','P','O','N','o','n','m','l','k','j','i','R','S','T','G','H','I','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','s','Y','X','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','j','C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','2','3','4','5','6','z','y','i','R','S','T','G','F','E','D','C','C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','v','C','G','0','1','L','Q','R','i','j','k','w','v','X','W','V','U','J','K','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','g','Y','X','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','g','Y','X','j','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','Y','X','v','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B']
theorem raw21_chunk_checked_4737 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4737 raw21ChunkInput4737=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4737 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4737 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4737 [] raw21_chunk_checked_4737
#print axioms raw21_chunk_evidence_4737

def raw21ChunkInput4782 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K']
theorem raw21_chunk_checked_4782 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4782 raw21ChunkInput4782=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4782 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4782 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4782 [] raw21_chunk_checked_4782
#print axioms raw21_chunk_evidence_4782

def raw21ChunkInput4803 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','m','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','m','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','s','Y','Z','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','i','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','m','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','m','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','g','Y','Z','l','k','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','x','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','i','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','l','k','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','v','Z','a','A','B']
theorem raw21_chunk_checked_4803 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4803 raw21ChunkInput4803=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4803 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4803 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4803 [] raw21_chunk_checked_4803
#print axioms raw21_chunk_evidence_4803

end FullTurnCertificate
