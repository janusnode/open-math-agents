import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput474 : List Char := ['C','G','0','1','L','M','N','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_474 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode474 raw18ChunkInput474=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_474 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode474 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput474 [] raw18_chunk_checked_474
#print axioms raw18_chunk_evidence_474

def raw18ChunkInput480 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','N','s','r','q','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_480 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode480 raw18ChunkInput480=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_480 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode480 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput480 [] raw18_chunk_checked_480
#print axioms raw18_chunk_evidence_480

def raw18ChunkInput486 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','N','s','r','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_486 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode486 raw18ChunkInput486=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_486 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode486 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput486 [] raw18_chunk_checked_486
#print axioms raw18_chunk_evidence_486

def raw18ChunkInput490 : List Char := ['C','G','0','1','L','Q','l','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_490 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode490 raw18ChunkInput490=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_490 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode490 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput490 [] raw18_chunk_checked_490
#print axioms raw18_chunk_evidence_490

end FullTurnCertificate
