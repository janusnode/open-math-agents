import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5206 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','l','k','W','V','O','D','U','J','K','0','1','2','3','4','h','l','m','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V']
theorem raw21_chunk_checked_5206 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5206 raw21ChunkInput5206=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5206 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5206 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5206 [] raw21_chunk_checked_5206
#print axioms raw21_chunk_evidence_5206

def raw21ChunkInput5223 : List Char := ['O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x']
theorem raw21_chunk_checked_5223 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5223 raw21ChunkInput5223=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5223 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5223 [] raw21_chunk_checked_5223
#print axioms raw21_chunk_evidence_5223

def raw21ChunkInput5232 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','l','k','W','V','O','D','U','J','K','0','1','2','3','4','h','l','m','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V']
theorem raw21_chunk_checked_5232 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5232 raw21ChunkInput5232=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5232 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5232 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5232 [] raw21_chunk_checked_5232
#print axioms raw21_chunk_evidence_5232

def raw21ChunkInput5257 : List Char := ['C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5257 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5257 raw21ChunkInput5257=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5257 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5257 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5257 [] raw21_chunk_checked_5257
#print axioms raw21_chunk_evidence_5257

end FullTurnCertificate
