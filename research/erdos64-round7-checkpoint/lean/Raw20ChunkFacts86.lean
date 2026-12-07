import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1471 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1471 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1471 raw20ChunkInput1471=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1471 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1471 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1471 [] raw20_chunk_checked_1471
#print axioms raw20_chunk_evidence_1471

def raw20ChunkInput1474 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_1474 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1474 raw20ChunkInput1474=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1474 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1474 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1474 [] raw20_chunk_checked_1474
#print axioms raw20_chunk_evidence_1474

def raw20ChunkInput1477 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1477 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1477 raw20ChunkInput1477=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1477 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1477 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1477 [] raw20_chunk_checked_1477
#print axioms raw20_chunk_evidence_1477

def raw20ChunkInput1480 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3']
theorem raw20_chunk_checked_1480 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1480 raw20ChunkInput1480=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1480 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1480 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1480 [] raw20_chunk_checked_1480
#print axioms raw20_chunk_evidence_1480

end FullTurnCertificate
