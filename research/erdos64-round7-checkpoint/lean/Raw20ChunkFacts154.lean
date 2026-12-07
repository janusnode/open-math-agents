import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3626 : List Char := ['O','D','w','R','S','T','Y','X','D','C','2','3','4','5','6','O','D','w','R','S','T','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3626 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3626 raw20ChunkInput3626=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3626 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3626 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3626 [] raw20_chunk_checked_3626
#print axioms raw20_chunk_evidence_3626

def raw20ChunkInput3629 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3629 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3629 raw20ChunkInput3629=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3629 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3629 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3629 [] raw20_chunk_checked_3629
#print axioms raw20_chunk_evidence_3629

def raw20ChunkInput3632 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C']
theorem raw20_chunk_checked_3632 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3632 raw20ChunkInput3632=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3632 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3632 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3632 [] raw20_chunk_checked_3632
#print axioms raw20_chunk_evidence_3632

def raw20ChunkInput3635 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3635 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3635 raw20ChunkInput3635=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3635 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3635 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3635 [] raw20_chunk_checked_3635
#print axioms raw20_chunk_evidence_3635

end FullTurnCertificate
