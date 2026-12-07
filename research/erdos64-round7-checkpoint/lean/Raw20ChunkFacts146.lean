import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3541 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3541 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3541 raw20ChunkInput3541=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3541 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3541 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3541 [] raw20_chunk_checked_3541
#print axioms raw20_chunk_evidence_3541

def raw20ChunkInput3543 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3543 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3543 raw20ChunkInput3543=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3543 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3543 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3543 [] raw20_chunk_checked_3543
#print axioms raw20_chunk_evidence_3543

def raw20ChunkInput3545 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3545 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3545 raw20ChunkInput3545=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3545 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3545 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3545 [] raw20_chunk_checked_3545
#print axioms raw20_chunk_evidence_3545

def raw20ChunkInput3547 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3547 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3547 raw20ChunkInput3547=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3547 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3547 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3547 [] raw20_chunk_checked_3547
#print axioms raw20_chunk_evidence_3547

end FullTurnCertificate
