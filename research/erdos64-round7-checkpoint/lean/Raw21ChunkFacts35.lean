import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput150 : List Char := ['C','G','1','2','3','4','h','g','t','u','v','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_150 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode150 raw21ChunkInput150=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_150 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode150 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput150 [] raw21_chunk_checked_150
#print axioms raw21_chunk_evidence_150

def raw21ChunkInput151 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_151 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode151 raw21ChunkInput151=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_151 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode151 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput151 [] raw21_chunk_checked_151
#print axioms raw21_chunk_evidence_151

def raw21ChunkInput152 : List Char := ['O','D','R','i','j','k','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_152 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode152 raw21ChunkInput152=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_152 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode152 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput152 [] raw21_chunk_checked_152
#print axioms raw21_chunk_evidence_152

def raw21ChunkInput153 : List Char := ['C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_153 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode153 raw21ChunkInput153=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_153 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode153 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput153 [] raw21_chunk_checked_153
#print axioms raw21_chunk_evidence_153

end FullTurnCertificate
