import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput13 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','n','o','N','M','L']
theorem raw21_chunk_checked_13 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode13 raw21ChunkInput13=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_13 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode13 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput13 [] raw21_chunk_checked_13
#print axioms raw21_chunk_evidence_13

def raw21ChunkInput14 : List Char := ['C','G','5','6','7','P','O','N','o','n','m','l','v','w','x','y','z','-']
theorem raw21_chunk_checked_14 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode14 raw21ChunkInput14=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_14 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode14 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput14 [] raw21_chunk_checked_14
#print axioms raw21_chunk_evidence_14

def raw21ChunkInput15 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_15 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode15 raw21ChunkInput15=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_15 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode15 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput15 [] raw21_chunk_checked_15
#print axioms raw21_chunk_evidence_15

def raw21ChunkInput16 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','n','o','N','M','L']
theorem raw21_chunk_checked_16 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode16 raw21ChunkInput16=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_16 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode16 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput16 [] raw21_chunk_checked_16
#print axioms raw21_chunk_evidence_16

end FullTurnCertificate
