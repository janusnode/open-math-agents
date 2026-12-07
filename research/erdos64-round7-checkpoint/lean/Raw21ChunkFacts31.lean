import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput134 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','t','u','i','R','Q','L']
theorem raw21_chunk_checked_134 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode134 raw21ChunkInput134=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_134 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode134 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput134 [] raw21_chunk_checked_134
#print axioms raw21_chunk_evidence_134

def raw21ChunkInput135 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_135 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode135 raw21ChunkInput135=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_135 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode135 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput135 [] raw21_chunk_checked_135
#print axioms raw21_chunk_evidence_135

def raw21ChunkInput136 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_136 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode136 raw21ChunkInput136=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_136 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode136 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput136 [] raw21_chunk_checked_136
#print axioms raw21_chunk_evidence_136

def raw21ChunkInput137 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','k','l','z','-']
theorem raw21_chunk_checked_137 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode137 raw21ChunkInput137=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_137 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode137 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput137 [] raw21_chunk_checked_137
#print axioms raw21_chunk_evidence_137

end FullTurnCertificate
