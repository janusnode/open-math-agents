import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput895 : List Char := ['O','D','Q','R','S','T','s','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','s','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_895 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode895 raw20ChunkInput895=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_895 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode895 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput895 [] raw20_chunk_checked_895
#print axioms raw20_chunk_evidence_895

def raw20ChunkInput898 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_898 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode898 raw20ChunkInput898=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_898 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode898 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput898 [] raw20_chunk_checked_898
#print axioms raw20_chunk_evidence_898

def raw20ChunkInput901 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_901 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode901 raw20ChunkInput901=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_901 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode901 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput901 [] raw20_chunk_checked_901
#print axioms raw20_chunk_evidence_901

def raw20ChunkInput904 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_904 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode904 raw20ChunkInput904=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_904 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode904 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput904 [] raw20_chunk_checked_904
#print axioms raw20_chunk_evidence_904

end FullTurnCertificate
