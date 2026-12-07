import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput87 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','l','m','n','X','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W']
theorem raw18_chunk_checked_87 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode87 raw18ChunkInput87=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_87 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode87 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput87 [] raw18_chunk_checked_87
#print axioms raw18_chunk_evidence_87

def raw18ChunkInput93 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','l','m','n','X','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y']
theorem raw18_chunk_checked_93 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode93 raw18ChunkInput93=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_93 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode93 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput93 [] raw18_chunk_checked_93
#print axioms raw18_chunk_evidence_93

def raw18ChunkInput99 : List Char := ['C','G','0','1','L','M','t','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_99 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode99 raw18ChunkInput99=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_99 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode99 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput99 [] raw18_chunk_checked_99
#print axioms raw18_chunk_evidence_99

def raw18ChunkInput105 : List Char := ['C','G','7','8','9','A','a','Z','Y','X','q','r','s','t','M','N','O','P','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_105 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode105 raw18ChunkInput105=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_105 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode105 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput105 [] raw18_chunk_checked_105
#print axioms raw18_chunk_evidence_105

end FullTurnCertificate
