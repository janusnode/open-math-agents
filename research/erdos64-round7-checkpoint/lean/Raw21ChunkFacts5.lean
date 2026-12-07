import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput29 : List Char := ['O','D','7','P','O','N','o','n','m','t','s','h','4','5','6']
theorem raw21_chunk_checked_29 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode29 raw21ChunkInput29=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_29 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode29 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput29 [] raw21_chunk_checked_29
#print axioms raw21_chunk_evidence_29

def raw21ChunkInput30 : List Char := ['O','D','n','m','t','s','h','4','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_30 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode30 raw21ChunkInput30=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_30 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode30 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput30 [] raw21_chunk_checked_30
#print axioms raw21_chunk_evidence_30

def raw21ChunkInput31 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_31 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode31 raw21ChunkInput31=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_31 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode31 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput31 [] raw21_chunk_checked_31
#print axioms raw21_chunk_evidence_31

def raw21ChunkInput32 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_32 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode32 raw21ChunkInput32=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_32 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode32 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput32 [] raw21_chunk_checked_32
#print axioms raw21_chunk_evidence_32

end FullTurnCertificate
