import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput109 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','d','e','3']
theorem raw20_chunk_checked_109 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode109 raw20ChunkInput109=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_109 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode109 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput109 [] raw20_chunk_checked_109
#print axioms raw20_chunk_evidence_109

def raw20ChunkInput112 : List Char := ['O','H','w','v','u','t','a','Z','Y','X','D','C','2','1','L','M','N','O','P','O','H','w','v','u','t','a','Z','Y','X','D','C','2','1','L','M','N','O','P']
theorem raw20_chunk_checked_112 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode112 raw20ChunkInput112=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_112 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode112 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput112 [] raw20_chunk_checked_112
#print axioms raw20_chunk_evidence_112

def raw20ChunkInput115 : List Char := ['O','F','P','w','v','u','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','u','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_115 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode115 raw20ChunkInput115=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_115 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput115 [] raw20_chunk_checked_115
#print axioms raw20_chunk_evidence_115

def raw20ChunkInput118 : List Char := ['O','H','l','p','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_118 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode118 raw20ChunkInput118=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_118 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode118 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput118 [] raw20_chunk_checked_118
#print axioms raw20_chunk_evidence_118

end FullTurnCertificate
