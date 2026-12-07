import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput97 : List Char := ['C','G','2','1','L','M','N','O','P','w','v','u','t','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_97 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode97 raw20ChunkInput97=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_97 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode97 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput97 [] raw20_chunk_checked_97
#print axioms raw20_chunk_evidence_97

def raw20ChunkInput100 : List Char := ['C','G','2','1','L','M','N','O','P','w','v','u','t','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_100 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode100 raw20ChunkInput100=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_100 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode100 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput100 [] raw20_chunk_checked_100
#print axioms raw20_chunk_evidence_100

def raw20ChunkInput103 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_103 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode103 raw20ChunkInput103=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_103 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode103 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput103 [] raw20_chunk_checked_103
#print axioms raw20_chunk_evidence_103

def raw20ChunkInput106 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_106 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode106 raw20ChunkInput106=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_106 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode106 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput106 [] raw20_chunk_checked_106
#print axioms raw20_chunk_evidence_106

end FullTurnCertificate
