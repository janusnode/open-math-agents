import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput217 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_217 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode217 raw20ChunkInput217=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_217 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode217 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput217 [] raw20_chunk_checked_217
#print axioms raw20_chunk_evidence_217

def raw20ChunkInput220 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_220 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode220 raw20ChunkInput220=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_220 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode220 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput220 [] raw20_chunk_checked_220
#print axioms raw20_chunk_evidence_220

def raw20ChunkInput223 : List Char := ['O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_223 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode223 raw20ChunkInput223=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_223 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput223 [] raw20_chunk_checked_223
#print axioms raw20_chunk_evidence_223

def raw20ChunkInput226 : List Char := ['O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_226 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode226 raw20ChunkInput226=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_226 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode226 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput226 [] raw20_chunk_checked_226
#print axioms raw20_chunk_evidence_226

end FullTurnCertificate
