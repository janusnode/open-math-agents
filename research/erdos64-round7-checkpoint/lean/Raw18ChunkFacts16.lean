import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput520 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','N','s','r','X','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V']
theorem raw18_chunk_checked_520 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode520 raw18ChunkInput520=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_520 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode520 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput520 [] raw18_chunk_checked_520
#print axioms raw18_chunk_evidence_520

def raw18ChunkInput526 : List Char := ['C','G','0','1','L','Q','l','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_526 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode526 raw18ChunkInput526=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_526 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode526 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput526 [] raw18_chunk_checked_526
#print axioms raw18_chunk_evidence_526

def raw18ChunkInput532 : List Char := ['C','G','0','1','L','Q','l','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_532 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode532 raw18ChunkInput532=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_532 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode532 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput532 [] raw18_chunk_checked_532
#print axioms raw18_chunk_evidence_532

def raw18ChunkInput538 : List Char := ['C','G','0','1','L','Q','l','m','n','o','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_538 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode538 raw18ChunkInput538=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_538 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode538 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput538 [] raw18_chunk_checked_538
#print axioms raw18_chunk_evidence_538

end FullTurnCertificate
