import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput122 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_122 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode122 raw21ChunkInput122=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_122 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode122 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput122 [] raw21_chunk_checked_122
#print axioms raw21_chunk_evidence_122

def raw21ChunkInput123 : List Char := ['C','G','1','2','3','4','h','g','t','u','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_123 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode123 raw21ChunkInput123=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_123 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode123 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput123 [] raw21_chunk_checked_123
#print axioms raw21_chunk_evidence_123

def raw21ChunkInput124 : List Char := ['O','F','i','j','k','x','y','z','-','5','4','3','2','1','L','Q','R']
theorem raw21_chunk_checked_124 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode124 raw21ChunkInput124=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_124 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode124 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput124 [] raw21_chunk_checked_124
#print axioms raw21_chunk_evidence_124

def raw21ChunkInput125 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_125 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode125 raw21ChunkInput125=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_125 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode125 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput125 [] raw21_chunk_checked_125
#print axioms raw21_chunk_evidence_125

end FullTurnCertificate
