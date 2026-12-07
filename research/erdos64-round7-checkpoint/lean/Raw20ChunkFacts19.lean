import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput241 : List Char := ['O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_241 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode241 raw20ChunkInput241=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_241 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode241 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput241 [] raw20_chunk_checked_241
#print axioms raw20_chunk_evidence_241

def raw20ChunkInput244 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','s','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','s','Y','X','D','C']
theorem raw20_chunk_checked_244 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode244 raw20ChunkInput244=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_244 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode244 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput244 [] raw20_chunk_checked_244
#print axioms raw20_chunk_evidence_244

def raw20ChunkInput247 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_247 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode247 raw20ChunkInput247=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_247 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode247 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput247 [] raw20_chunk_checked_247
#print axioms raw20_chunk_evidence_247

def raw20ChunkInput250 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_250 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode250 raw20ChunkInput250=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_250 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode250 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput250 [] raw20_chunk_checked_250
#print axioms raw20_chunk_evidence_250

end FullTurnCertificate
