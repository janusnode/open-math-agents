import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3033 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3033 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3033 raw20ChunkInput3033=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3033 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3033 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3033 [] raw20_chunk_checked_3033
#print axioms raw20_chunk_evidence_3033

def raw20ChunkInput3036 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3036 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3036 raw20ChunkInput3036=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3036 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3036 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3036 [] raw20_chunk_checked_3036
#print axioms raw20_chunk_evidence_3036

def raw20ChunkInput3039 : List Char := ['C','G','0','B','A','9','8','l','p','X','D','E','F','G','H','I','J','K','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_3039 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3039 raw20ChunkInput3039=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3039 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3039 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3039 [] raw20_chunk_checked_3039
#print axioms raw20_chunk_evidence_3039

def raw20ChunkInput3042 : List Char := ['C','G','0','B','A','9','8','l','p','X','D','E','F','G','H','I','J','K','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_3042 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3042 raw20ChunkInput3042=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3042 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3042 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3042 [] raw20_chunk_checked_3042
#print axioms raw20_chunk_evidence_3042

end FullTurnCertificate
