import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput229 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_229 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode229 raw20ChunkInput229=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_229 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode229 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput229 [] raw20_chunk_checked_229
#print axioms raw20_chunk_evidence_229

def raw20ChunkInput232 : List Char := ['C','G','2','1','L','M','N','O','P','w','Y','Z','a','b','c','d','e','3','C','G','2','1','L','M','N','O','P','w','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_232 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode232 raw20ChunkInput232=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_232 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode232 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput232 [] raw20_chunk_checked_232
#print axioms raw20_chunk_evidence_232

def raw20ChunkInput235 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_235 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode235 raw20ChunkInput235=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_235 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode235 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput235 [] raw20_chunk_checked_235
#print axioms raw20_chunk_evidence_235

def raw20ChunkInput238 : List Char := ['O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_238 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode238 raw20ChunkInput238=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_238 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode238 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput238 [] raw20_chunk_checked_238
#print axioms raw20_chunk_evidence_238

end FullTurnCertificate
