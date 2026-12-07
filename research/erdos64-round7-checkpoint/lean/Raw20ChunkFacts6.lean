import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput85 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_85 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode85 raw20ChunkInput85=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_85 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode85 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput85 [] raw20_chunk_checked_85
#print axioms raw20_chunk_evidence_85

def raw20ChunkInput88 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_88 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode88 raw20ChunkInput88=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_88 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode88 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput88 [] raw20_chunk_checked_88
#print axioms raw20_chunk_evidence_88

def raw20ChunkInput91 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_91 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode91 raw20ChunkInput91=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_91 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode91 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput91 [] raw20_chunk_checked_91
#print axioms raw20_chunk_evidence_91

def raw20ChunkInput94 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_94 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode94 raw20ChunkInput94=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_94 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode94 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput94 [] raw20_chunk_checked_94
#print axioms raw20_chunk_evidence_94

end FullTurnCertificate
