import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput157 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_157 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode157 raw20ChunkInput157=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_157 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode157 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput157 [] raw20_chunk_checked_157
#print axioms raw20_chunk_evidence_157

def raw20ChunkInput160 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','u','c','d','e','3']
theorem raw20_chunk_checked_160 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode160 raw20ChunkInput160=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_160 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode160 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput160 [] raw20_chunk_checked_160
#print axioms raw20_chunk_evidence_160

def raw20ChunkInput163 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_163 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode163 raw20ChunkInput163=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_163 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode163 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput163 [] raw20_chunk_checked_163
#print axioms raw20_chunk_evidence_163

def raw20ChunkInput166 : List Char := ['O','H','w','v','u','b','a','Z','Y','X','D','C','2','1','L','M','N','O','P','O','H','w','v','u','b','a','Z','Y','X','D','C','2','1','L','M','N','O','P']
theorem raw20_chunk_checked_166 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode166 raw20ChunkInput166=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_166 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode166 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput166 [] raw20_chunk_checked_166
#print axioms raw20_chunk_evidence_166

end FullTurnCertificate
