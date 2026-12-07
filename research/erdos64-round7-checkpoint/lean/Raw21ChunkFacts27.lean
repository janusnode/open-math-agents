import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput118 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_118 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode118 raw21ChunkInput118=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_118 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode118 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput118 [] raw21_chunk_checked_118
#print axioms raw21_chunk_evidence_118

def raw21ChunkInput119 : List Char := ['O','D','n','m','x','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_119 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode119 raw21ChunkInput119=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_119 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode119 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput119 [] raw21_chunk_checked_119
#print axioms raw21_chunk_evidence_119

def raw21ChunkInput120 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_120 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode120 raw21ChunkInput120=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_120 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode120 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput120 [] raw21_chunk_checked_120
#print axioms raw21_chunk_evidence_120

def raw21ChunkInput121 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_121 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode121 raw21ChunkInput121=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_121 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode121 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput121 [] raw21_chunk_checked_121
#print axioms raw21_chunk_evidence_121

end FullTurnCertificate
