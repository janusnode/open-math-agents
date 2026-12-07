import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4838 : List Char := ['S','A','z','y','x','w','a','A','9','8','7','6','S','A','y','k','l','a','A','9','8','7','6','z','S','A','j','k','l','a','A','9','8','7','6','z','S','A','j','k','w','a','A','9','8','7','6','z','S','A','7','8','9','A','a','w','x','y','z','6','S','A','y','k','l','a','A','9','8','7','6','z','S','A','j','k','l','a','A','9','8','7','6','z','S','A','j','k','w','a','A','9','8','7','6','z']
theorem raw21_chunk_checked_4838 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4838 raw21ChunkInput4838=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4838 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4838 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4838 [] raw21_chunk_checked_4838
#print axioms raw21_chunk_evidence_4838

def raw21ChunkInput4851 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','L','Q','R','i','j','W','X','g','h','4','3','2','1','O','D','L','Q','R','i','j','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','L','Q','R','i','v','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1']
theorem raw21_chunk_checked_4851 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4851 raw21ChunkInput4851=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4851 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4851 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4851 [] raw21_chunk_checked_4851
#print axioms raw21_chunk_evidence_4851

def raw21ChunkInput4892 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1']
theorem raw21_chunk_checked_4892 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4892 raw21ChunkInput4892=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4892 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4892 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4892 [] raw21_chunk_checked_4892
#print axioms raw21_chunk_evidence_4892

def raw21ChunkInput4907 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1']
theorem raw21_chunk_checked_4907 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode4907 raw21ChunkInput4907=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4907 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4907 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4907 [] raw21_chunk_checked_4907
#print axioms raw21_chunk_evidence_4907

end FullTurnCertificate
