import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput169 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','u','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','u','f','g']
theorem raw14_chunk_checked_169 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode169 raw14ChunkInput169=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_169 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode169 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput169 [] raw14_chunk_checked_169
#print axioms raw14_chunk_evidence_169

def raw14ChunkInput176 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','u','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','u','f','g']
theorem raw14_chunk_checked_176 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode176 raw14ChunkInput176=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_176 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode176 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput176 [] raw14_chunk_checked_176
#print axioms raw14_chunk_evidence_176

def raw14ChunkInput183 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','x','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','x','g']
theorem raw14_chunk_checked_183 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode183 raw14ChunkInput183=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_183 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode183 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput183 [] raw14_chunk_checked_183
#print axioms raw14_chunk_evidence_183

def raw14ChunkInput190 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_190 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode190 raw14ChunkInput190=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_190 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput190 [] raw14_chunk_checked_190
#print axioms raw14_chunk_evidence_190

end FullTurnCertificate
