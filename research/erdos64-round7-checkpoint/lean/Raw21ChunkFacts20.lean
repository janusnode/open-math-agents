import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput90 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','n','o','N','M','L']
theorem raw21_chunk_checked_90 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode90 raw21ChunkInput90=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_90 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode90 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput90 [] raw21_chunk_checked_90
#print axioms raw21_chunk_evidence_90

def raw21ChunkInput91 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','m','n','o','N','M','L']
theorem raw21_chunk_checked_91 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode91 raw21ChunkInput91=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_91 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode91 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput91 [] raw21_chunk_checked_91
#print axioms raw21_chunk_evidence_91

def raw21ChunkInput92 : List Char := ['O','D','n','m','l','g','h','4','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_92 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode92 raw21ChunkInput92=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_92 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode92 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput92 [] raw21_chunk_checked_92
#print axioms raw21_chunk_evidence_92

def raw21ChunkInput93 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_93 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode93 raw21ChunkInput93=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_93 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode93 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput93 [] raw21_chunk_checked_93
#print axioms raw21_chunk_evidence_93

end FullTurnCertificate
