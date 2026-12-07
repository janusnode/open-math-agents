import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput851 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_851 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode851 raw20ChunkInput851=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_851 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode851 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput851 [] raw20_chunk_checked_851
#print axioms raw20_chunk_evidence_851

def raw20ChunkInput853 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_853 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode853 raw20ChunkInput853=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_853 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode853 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput853 [] raw20_chunk_checked_853
#print axioms raw20_chunk_evidence_853

def raw20ChunkInput855 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_855 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode855 raw20ChunkInput855=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_855 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode855 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput855 [] raw20_chunk_checked_855
#print axioms raw20_chunk_evidence_855

def raw20ChunkInput857 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_857 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode857 raw20ChunkInput857=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_857 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode857 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput857 [] raw20_chunk_checked_857
#print axioms raw20_chunk_evidence_857

end FullTurnCertificate
