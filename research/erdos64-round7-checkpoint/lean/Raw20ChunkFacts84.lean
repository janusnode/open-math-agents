import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1447 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','t','s','Y','X','D','C']
theorem raw20_chunk_checked_1447 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1447 raw20ChunkInput1447=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1447 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1447 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1447 [] raw20_chunk_checked_1447
#print axioms raw20_chunk_evidence_1447

def raw20ChunkInput1450 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C']
theorem raw20_chunk_checked_1450 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1450 raw20ChunkInput1450=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1450 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1450 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1450 [] raw20_chunk_checked_1450
#print axioms raw20_chunk_evidence_1450

def raw20ChunkInput1453 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','t','b','c','d','e','3']
theorem raw20_chunk_checked_1453 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1453 raw20ChunkInput1453=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1453 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1453 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1453 [] raw20_chunk_checked_1453
#print axioms raw20_chunk_evidence_1453

def raw20ChunkInput1456 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1456 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1456 raw20ChunkInput1456=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1456 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1456 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1456 [] raw20_chunk_checked_1456
#print axioms raw20_chunk_evidence_1456

end FullTurnCertificate
