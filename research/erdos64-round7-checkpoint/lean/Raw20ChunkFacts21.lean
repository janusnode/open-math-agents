import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput267 : List Char := ['O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_267 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode267 raw20ChunkInput267=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_267 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode267 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput267 [] raw20_chunk_checked_267
#print axioms raw20_chunk_evidence_267

def raw20ChunkInput271 : List Char := ['C','G','2','1','L','M','N','O','P','w','Y','Z','a','b','c','d','e','3','C','G','2','1','L','M','N','O','P','w','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','f','g','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_271 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode271 raw20ChunkInput271=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_271 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode271 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput271 [] raw20_chunk_checked_271
#print axioms raw20_chunk_evidence_271

def raw20ChunkInput275 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_275 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode275 raw20ChunkInput275=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_275 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode275 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput275 [] raw20_chunk_checked_275
#print axioms raw20_chunk_evidence_275

def raw20ChunkInput279 : List Char := ['O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','W','V','f','g','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_279 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode279 raw20ChunkInput279=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_279 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode279 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput279 [] raw20_chunk_checked_279
#print axioms raw20_chunk_evidence_279

end FullTurnCertificate
