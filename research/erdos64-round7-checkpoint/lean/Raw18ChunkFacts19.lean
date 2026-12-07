import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput643 : List Char := ['C','G','0','1','L','M','N','s','r','q','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_643 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode643 raw18ChunkInput643=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_643 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode643 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput643 [] raw18_chunk_checked_643
#print axioms raw18_chunk_evidence_643

def raw18ChunkInput649 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','R','m','n','X','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W']
theorem raw18_chunk_checked_649 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode649 raw18ChunkInput649=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_649 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode649 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput649 [] raw18_chunk_checked_649
#print axioms raw18_chunk_evidence_649

def raw18ChunkInput655 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','R','m','n','X','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y']
theorem raw18_chunk_checked_655 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode655 raw18ChunkInput655=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_655 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode655 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput655 [] raw18_chunk_checked_655
#print axioms raw18_chunk_evidence_655

def raw18ChunkInput661 : List Char := ['C','G','0','1','L','M','N','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_661 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode661 raw18ChunkInput661=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_661 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode661 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput661 [] raw18_chunk_checked_661
#print axioms raw18_chunk_evidence_661

end FullTurnCertificate
