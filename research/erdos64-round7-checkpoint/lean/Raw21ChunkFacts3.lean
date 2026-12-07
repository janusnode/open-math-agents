import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput21 : List Char := ['O','D','n','w','x','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_21 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode21 raw21ChunkInput21=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_21 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode21 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput21 [] raw21_chunk_checked_21
#print axioms raw21_chunk_evidence_21

def raw21ChunkInput22 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','j','i','R','Q','L']
theorem raw21_chunk_checked_22 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode22 raw21ChunkInput22=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_22 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode22 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput22 [] raw21_chunk_checked_22
#print axioms raw21_chunk_evidence_22

def raw21ChunkInput23 : List Char := ['C','G','2','3','4','h','s','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_23 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode23 raw21ChunkInput23=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_23 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode23 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput23 [] raw21_chunk_checked_23
#print axioms raw21_chunk_evidence_23

def raw21ChunkInput24 : List Char := ['C','G','2','3','4','h','s','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_24 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode24 raw21ChunkInput24=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_24 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode24 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput24 [] raw21_chunk_checked_24
#print axioms raw21_chunk_evidence_24

end FullTurnCertificate
