import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput98 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','k','j','i','R','Q','L']
theorem raw21_chunk_checked_98 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode98 raw21ChunkInput98=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_98 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode98 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput98 [] raw21_chunk_checked_98
#print axioms raw21_chunk_evidence_98

def raw21ChunkInput99 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_99 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode99 raw21ChunkInput99=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_99 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode99 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput99 [] raw21_chunk_checked_99
#print axioms raw21_chunk_evidence_99

def raw21ChunkInput100 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_100 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode100 raw21ChunkInput100=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_100 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode100 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput100 [] raw21_chunk_checked_100
#print axioms raw21_chunk_evidence_100

def raw21ChunkInput101 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_101 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode101 raw21ChunkInput101=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_101 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode101 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput101 [] raw21_chunk_checked_101
#print axioms raw21_chunk_evidence_101

end FullTurnCertificate
