import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3009 : List Char := ['O','F','v','u','t','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','u','t','s','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3009 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3009 raw20ChunkInput3009=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3009 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3009 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3009 [] raw20_chunk_checked_3009
#print axioms raw20_chunk_evidence_3009

def raw20ChunkInput3012 : List Char := ['O','D','w','v','u','t','Y','X','D','C','2','3','4','5','6','O','D','w','v','u','t','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3012 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3012 raw20ChunkInput3012=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3012 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3012 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3012 [] raw20_chunk_checked_3012
#print axioms raw20_chunk_evidence_3012

def raw20ChunkInput3015 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3015 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3015 raw20ChunkInput3015=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3015 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3015 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3015 [] raw20_chunk_checked_3015
#print axioms raw20_chunk_evidence_3015

def raw20ChunkInput3018 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3018 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3018 raw20ChunkInput3018=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3018 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3018 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3018 [] raw20_chunk_checked_3018
#print axioms raw20_chunk_evidence_3018

end FullTurnCertificate
