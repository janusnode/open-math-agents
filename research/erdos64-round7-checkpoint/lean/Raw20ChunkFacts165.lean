import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3942 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3942 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3942 raw20ChunkInput3942=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3942 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3942 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3942 [] raw20_chunk_checked_3942
#print axioms raw20_chunk_evidence_3942

def raw20ChunkInput3944 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3944 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3944 raw20ChunkInput3944=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3944 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3944 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3944 [] raw20_chunk_checked_3944
#print axioms raw20_chunk_evidence_3944

def raw20ChunkInput3946 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3946 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3946 raw20ChunkInput3946=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3946 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3946 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3946 [] raw20_chunk_checked_3946
#print axioms raw20_chunk_evidence_3946

def raw20ChunkInput3948 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3948 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3948 raw20ChunkInput3948=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3948 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3948 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3948 [] raw20_chunk_checked_3948
#print axioms raw20_chunk_evidence_3948

end FullTurnCertificate
