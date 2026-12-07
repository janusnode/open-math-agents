import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput154 : List Char := ['C','G','1','2','3','4','h','g','t','u','v','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_154 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode154 raw21ChunkInput154=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_154 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode154 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput154 [] raw21_chunk_checked_154
#print axioms raw21_chunk_evidence_154

def raw21ChunkInput155 : List Char := ['O','D','R','i','j','k','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_155 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode155 raw21ChunkInput155=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_155 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode155 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput155 [] raw21_chunk_checked_155
#print axioms raw21_chunk_evidence_155

def raw21ChunkInput156 : List Char := ['C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_156 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode156 raw21ChunkInput156=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_156 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode156 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput156 [] raw21_chunk_checked_156
#print axioms raw21_chunk_evidence_156

def raw21ChunkInput157 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_157 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode157 raw21ChunkInput157=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_157 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode157 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput157 [] raw21_chunk_checked_157
#print axioms raw21_chunk_evidence_157

end FullTurnCertificate
