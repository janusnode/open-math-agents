import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5062 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B']
theorem raw21_chunk_checked_5062 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5062 raw21ChunkInput5062=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5062 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5062 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5062 [] raw21_chunk_checked_5062
#print axioms raw21_chunk_evidence_5062

def raw21ChunkInput5085 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K']
theorem raw21_chunk_checked_5085 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5085 raw21ChunkInput5085=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5085 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5085 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5085 [] raw21_chunk_checked_5085
#print axioms raw21_chunk_evidence_5085

def raw21ChunkInput5098 : List Char := ['S','A','z','y','x','w','a','A','9','8','7','6','S','A','7','8','9','A','a','w','x','y','z','6','S','A','7','8','9','A','a','w','x','y','z','6','S','A','y','k','l','a','A','9','8','7','6','z','S','A','j','k','l','a','A','9','8','7','6','z','S','A','j','k','w','a','A','9','8','7','6','z','S','A','z','y','x','w','a','A','9','8','7','6','S','A','y','k','l','a','A','9','8','7','6','z','S','A','j','k','l','a','A','9','8','7','6','z','S','A','j','k','w','a','A','9','8','7','6','z']
theorem raw21_chunk_checked_5098 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5098 raw21ChunkInput5098=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5098 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5098 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5098 [] raw21_chunk_checked_5098
#print axioms raw21_chunk_evidence_5098

def raw21ChunkInput5113 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','k','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z']
theorem raw21_chunk_checked_5113 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5113 raw21ChunkInput5113=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5113 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5113 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5113 [] raw21_chunk_checked_5113
#print axioms raw21_chunk_evidence_5113

end FullTurnCertificate
