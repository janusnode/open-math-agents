import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3045 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_3045 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3045 raw20ChunkInput3045=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3045 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3045 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3045 [] raw20_chunk_checked_3045
#print axioms raw20_chunk_evidence_3045

def raw20ChunkInput3048 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_3048 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3048 raw20ChunkInput3048=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3048 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3048 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3048 [] raw20_chunk_checked_3048
#print axioms raw20_chunk_evidence_3048

def raw20ChunkInput3051 : List Char := ['S','A','w','6','5','4','3','e','d','t','u','v','S','A','w','6','5','4','3','e','d','t','u','v']
theorem raw20_chunk_checked_3051 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3051 raw20ChunkInput3051=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3051 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3051 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3051 [] raw20_chunk_checked_3051
#print axioms raw20_chunk_evidence_3051

def raw20ChunkInput3054 : List Char := ['S','8','6','5','4','3','e','u','v','w','S','8','6','5','4','3','e','u','v','w']
theorem raw20_chunk_checked_3054 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3054 raw20ChunkInput3054=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3054 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3054 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3054 [] raw20_chunk_checked_3054
#print axioms raw20_chunk_evidence_3054

end FullTurnCertificate
