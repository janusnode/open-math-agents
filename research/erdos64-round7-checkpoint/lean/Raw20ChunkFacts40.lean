import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput919 : List Char := ['O','H','l','p','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_919 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode919 raw20ChunkInput919=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_919 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode919 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput919 [] raw20_chunk_checked_919
#print axioms raw20_chunk_evidence_919

def raw20ChunkInput922 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_922 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode922 raw20ChunkInput922=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_922 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode922 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput922 [] raw20_chunk_checked_922
#print axioms raw20_chunk_evidence_922

def raw20ChunkInput925 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_925 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode925 raw20ChunkInput925=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_925 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode925 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput925 [] raw20_chunk_checked_925
#print axioms raw20_chunk_evidence_925

def raw20ChunkInput928 : List Char := ['O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_928 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode928 raw20ChunkInput928=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_928 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode928 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput928 [] raw20_chunk_checked_928
#print axioms raw20_chunk_evidence_928

end FullTurnCertificate
