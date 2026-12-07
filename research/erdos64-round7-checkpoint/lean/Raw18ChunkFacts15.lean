import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput496 : List Char := ['C','G','0','1','L','Q','l','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_496 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode496 raw18ChunkInput496=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_496 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode496 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput496 [] raw18_chunk_checked_496
#print axioms raw18_chunk_evidence_496

def raw18ChunkInput502 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','N','s','r','X','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z']
theorem raw18_chunk_checked_502 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode502 raw18ChunkInput502=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_502 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode502 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput502 [] raw18_chunk_checked_502
#print axioms raw18_chunk_evidence_502

def raw18ChunkInput508 : List Char := ['C','G','0','B','A','9','8','7','P','O','N','s','r','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_508 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode508 raw18ChunkInput508=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_508 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode508 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput508 [] raw18_chunk_checked_508
#print axioms raw18_chunk_evidence_508

def raw18ChunkInput514 : List Char := ['C','G','G','H','I','J','U','V','W','X','o','n','m','l','Q','R','S','T','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_514 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode514 raw18ChunkInput514=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_514 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode514 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput514 [] raw18_chunk_checked_514
#print axioms raw18_chunk_evidence_514

end FullTurnCertificate
