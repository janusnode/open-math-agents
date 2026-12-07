import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4555 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4555 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4555 raw21ChunkInput4555=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4555 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4555 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4555 [] raw21_chunk_checked_4555
#print axioms raw21_chunk_evidence_4555

def raw21ChunkInput4556 : List Char := ['C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4556 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4556 raw21ChunkInput4556=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4556 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4556 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4556 [] raw21_chunk_checked_4556
#print axioms raw21_chunk_evidence_4556

def raw21ChunkInput4557 : List Char := ['O','D','P','O','N','o','n','m','l','k','x','y','z','6','7']
theorem raw21_chunk_checked_4557 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4557 raw21ChunkInput4557=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4557 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4557 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4557 [] raw21_chunk_checked_4557
#print axioms raw21_chunk_evidence_4557

def raw21ChunkInput4558 : List Char := ['O','D','P','O','N','o','n','m','l','k','j','y','z','6','7']
theorem raw21_chunk_checked_4558 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4558 raw21ChunkInput4558=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4558 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4558 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4558 [] raw21_chunk_checked_4558
#print axioms raw21_chunk_evidence_4558

end FullTurnCertificate
