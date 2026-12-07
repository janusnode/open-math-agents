import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput61 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_61 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode61 raw21ChunkInput61=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_61 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode61 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput61 [] raw21_chunk_checked_61
#print axioms raw21_chunk_evidence_61

def raw21ChunkInput62 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_62 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode62 raw21ChunkInput62=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_62 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode62 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput62 [] raw21_chunk_checked_62
#print axioms raw21_chunk_evidence_62

def raw21ChunkInput63 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','k','l','z','-']
theorem raw21_chunk_checked_63 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode63 raw21ChunkInput63=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_63 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode63 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput63 [] raw21_chunk_checked_63
#print axioms raw21_chunk_evidence_63

def raw21ChunkInput64 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','5','-','z','y','l','k']
theorem raw21_chunk_checked_64 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode64 raw21ChunkInput64=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_64 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode64 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput64 [] raw21_chunk_checked_64
#print axioms raw21_chunk_evidence_64

end FullTurnCertificate
