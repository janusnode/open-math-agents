import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput193 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_193 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode193 raw20ChunkInput193=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_193 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode193 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput193 [] raw20_chunk_checked_193
#print axioms raw20_chunk_evidence_193

def raw20ChunkInput196 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_196 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode196 raw20ChunkInput196=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_196 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode196 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput196 [] raw20_chunk_checked_196
#print axioms raw20_chunk_evidence_196

def raw20ChunkInput199 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_199 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode199 raw20ChunkInput199=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_199 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode199 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput199 [] raw20_chunk_checked_199
#print axioms raw20_chunk_evidence_199

def raw20ChunkInput202 : List Char := ['O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','u','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_202 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode202 raw20ChunkInput202=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_202 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode202 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput202 [] raw20_chunk_checked_202
#print axioms raw20_chunk_evidence_202

end FullTurnCertificate
