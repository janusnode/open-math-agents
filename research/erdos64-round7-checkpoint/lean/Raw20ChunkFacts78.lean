import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1384 : List Char := ['C','G','2','1','0','K','J','Q','R','S','t','s','r','b','c','d','e','3']
theorem raw20_chunk_checked_1384 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1384 raw20ChunkInput1384=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1384 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1384 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1384 [] raw20_chunk_checked_1384
#print axioms raw20_chunk_evidence_1384

def raw20ChunkInput1386 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','s','c','d','e','3']
theorem raw20_chunk_checked_1386 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1386 raw20ChunkInput1386=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1386 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1386 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1386 [] raw20_chunk_checked_1386
#print axioms raw20_chunk_evidence_1386

def raw20ChunkInput1388 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1388 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1388 raw20ChunkInput1388=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1388 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1388 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1388 [] raw20_chunk_checked_1388
#print axioms raw20_chunk_evidence_1388

def raw20ChunkInput1390 : List Char := ['O','D','Q','R','S','t','s','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1390 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1390 raw20ChunkInput1390=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1390 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1390 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1390 [] raw20_chunk_checked_1390
#print axioms raw20_chunk_evidence_1390

end FullTurnCertificate
