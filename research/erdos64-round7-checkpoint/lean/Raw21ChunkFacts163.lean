import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4547 : List Char := ['C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4547 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4547 raw21ChunkInput4547=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4547 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4547 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4547 [] raw21_chunk_checked_4547
#print axioms raw21_chunk_evidence_4547

def raw21ChunkInput4548 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_4548 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4548 raw21ChunkInput4548=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4548 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4548 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4548 [] raw21_chunk_checked_4548
#print axioms raw21_chunk_evidence_4548

def raw21ChunkInput4549 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j']
theorem raw21_chunk_checked_4549 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4549 raw21ChunkInput4549=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4549 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4549 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4549 [] raw21_chunk_checked_4549
#print axioms raw21_chunk_evidence_4549

def raw21ChunkInput4550 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','6','z','y','x']
theorem raw21_chunk_checked_4550 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4550 raw21ChunkInput4550=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4550 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4550 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4550 [] raw21_chunk_checked_4550
#print axioms raw21_chunk_evidence_4550

end FullTurnCertificate
