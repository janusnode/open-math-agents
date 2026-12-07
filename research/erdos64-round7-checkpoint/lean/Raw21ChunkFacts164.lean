import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4551 : List Char := ['O','D','P','O','N','o','n','m','l','w','x','y','z','6','7']
theorem raw21_chunk_checked_4551 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4551 raw21ChunkInput4551=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4551 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4551 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4551 [] raw21_chunk_checked_4551
#print axioms raw21_chunk_evidence_4551

def raw21ChunkInput4552 : List Char := ['C','G','0','1','L','Q','R','i','w','x','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4552 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4552 raw21ChunkInput4552=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4552 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4552 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4552 [] raw21_chunk_checked_4552
#print axioms raw21_chunk_evidence_4552

def raw21ChunkInput4553 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4553 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4553 raw21ChunkInput4553=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4553 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4553 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4553 [] raw21_chunk_checked_4553
#print axioms raw21_chunk_evidence_4553

def raw21ChunkInput4554 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4554 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4554 raw21ChunkInput4554=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4554 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4554 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4554 [] raw21_chunk_checked_4554
#print axioms raw21_chunk_evidence_4554

end FullTurnCertificate
