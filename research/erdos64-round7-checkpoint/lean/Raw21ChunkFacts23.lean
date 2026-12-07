import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput102 : List Char := ['C','G','1','2','3','4','h','g','t','n','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_102 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode102 raw21ChunkInput102=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_102 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode102 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput102 [] raw21_chunk_checked_102
#print axioms raw21_chunk_evidence_102

def raw21ChunkInput103 : List Char := ['O','D','n','m','t','g','h','4','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_103 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode103 raw21ChunkInput103=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_103 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode103 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput103 [] raw21_chunk_checked_103
#print axioms raw21_chunk_evidence_103

def raw21ChunkInput104 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_104 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode104 raw21ChunkInput104=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_104 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode104 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput104 [] raw21_chunk_checked_104
#print axioms raw21_chunk_evidence_104

def raw21ChunkInput105 : List Char := ['O','D','n','w','x','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_105 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode105 raw21ChunkInput105=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_105 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode105 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput105 [] raw21_chunk_checked_105
#print axioms raw21_chunk_evidence_105

end FullTurnCertificate
