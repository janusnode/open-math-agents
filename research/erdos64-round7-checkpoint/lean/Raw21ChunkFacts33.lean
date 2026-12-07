import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput142 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_142 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode142 raw21ChunkInput142=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_142 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode142 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput142 [] raw21_chunk_checked_142
#print axioms raw21_chunk_evidence_142

def raw21ChunkInput143 : List Char := ['O','D','R','i','j','y','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_143 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode143 raw21ChunkInput143=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_143 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode143 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput143 [] raw21_chunk_checked_143
#print axioms raw21_chunk_evidence_143

def raw21ChunkInput144 : List Char := ['O','D','n','m','l','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_144 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode144 raw21ChunkInput144=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_144 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode144 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput144 [] raw21_chunk_checked_144
#print axioms raw21_chunk_evidence_144

def raw21ChunkInput145 : List Char := ['C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_145 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode145 raw21ChunkInput145=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_145 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode145 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput145 [] raw21_chunk_checked_145
#print axioms raw21_chunk_evidence_145

end FullTurnCertificate
