import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1495 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C']
theorem raw20_chunk_checked_1495 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1495 raw20ChunkInput1495=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1495 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1495 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1495 [] raw20_chunk_checked_1495
#print axioms raw20_chunk_evidence_1495

def raw20ChunkInput1498 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1498 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1498 raw20ChunkInput1498=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1498 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1498 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1498 [] raw20_chunk_checked_1498
#print axioms raw20_chunk_evidence_1498

def raw20ChunkInput1501 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1501 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1501 raw20ChunkInput1501=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1501 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1501 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1501 [] raw20_chunk_checked_1501
#print axioms raw20_chunk_evidence_1501

def raw20ChunkInput1504 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1504 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1504 raw20ChunkInput1504=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1504 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1504 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1504 [] raw20_chunk_checked_1504
#print axioms raw20_chunk_evidence_1504

end FullTurnCertificate
