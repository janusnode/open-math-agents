import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput114 : List Char := ['C','G','1','2','3','4','h','g','t','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_114 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode114 raw21ChunkInput114=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_114 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode114 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput114 [] raw21_chunk_checked_114
#print axioms raw21_chunk_evidence_114

def raw21ChunkInput115 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_115 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode115 raw21ChunkInput115=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_115 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput115 [] raw21_chunk_checked_115
#print axioms raw21_chunk_evidence_115

def raw21ChunkInput116 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_116 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode116 raw21ChunkInput116=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_116 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode116 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput116 [] raw21_chunk_checked_116
#print axioms raw21_chunk_evidence_116

def raw21ChunkInput117 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','t','u','o','N','M','L']
theorem raw21_chunk_checked_117 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode117 raw21ChunkInput117=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_117 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode117 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput117 [] raw21_chunk_checked_117
#print axioms raw21_chunk_evidence_117

end FullTurnCertificate
