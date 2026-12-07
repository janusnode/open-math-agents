import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3 : List Char := []
theorem raw20_chunk_checked_3 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport3
      raw20ChunkPlan3 raw20ChunkNode3 raw20ChunkInput3=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode3 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3 [] raw20_chunk_checked_3
#print axioms raw20_chunk_evidence_3

def raw20ChunkInput26 : List Char := ['C','W','2','1','0','B','A','9','8','l','p','q','r','s','t','u','v','w','P','7','6','5','4','3','e','d','c','b','a','Z','Y','X','D','C','C','W','2','1','0','B','A','9','8','l','k','q','r','s','t','u','v','w','P','7','6','5','4','3','e','d','c','b','a','Z','Y','X','D','C','C','G','1','0','B','A','W','V','f','g','u','v','w','P','O','N','M','L']
theorem raw20_chunk_checked_26 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode26 raw20ChunkInput26=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_26 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode26 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput26 [] raw20_chunk_checked_26
#print axioms raw20_chunk_evidence_26

def raw20ChunkInput30 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_30 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode30 raw20ChunkInput30=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_30 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode30 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput30 [] raw20_chunk_checked_30
#print axioms raw20_chunk_evidence_30

def raw20ChunkInput32 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_32 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode32 raw20ChunkInput32=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_32 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode32 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput32 [] raw20_chunk_checked_32
#print axioms raw20_chunk_evidence_32

end FullTurnCertificate
