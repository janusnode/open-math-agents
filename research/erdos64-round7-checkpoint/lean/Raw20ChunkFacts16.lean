import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput205 : List Char := ['O','F','8','l','p','q','r','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','r','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_205 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode205 raw20ChunkInput205=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_205 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode205 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput205 [] raw20_chunk_checked_205
#print axioms raw20_chunk_evidence_205

def raw20ChunkInput208 : List Char := ['O','F','8','l','p','q','r','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','r','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_208 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode208 raw20ChunkInput208=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_208 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode208 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput208 [] raw20_chunk_checked_208
#print axioms raw20_chunk_evidence_208

def raw20ChunkInput211 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C']
theorem raw20_chunk_checked_211 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode211 raw20ChunkInput211=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_211 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput211 [] raw20_chunk_checked_211
#print axioms raw20_chunk_evidence_211

def raw20ChunkInput214 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_214 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode214 raw20ChunkInput214=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_214 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode214 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput214 [] raw20_chunk_checked_214
#print axioms raw20_chunk_evidence_214

end FullTurnCertificate
