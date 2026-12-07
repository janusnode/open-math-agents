import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4567 : List Char := ['C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_4567 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4567 raw21ChunkInput4567=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4567 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4567 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4567 [] raw21_chunk_checked_4567
#print axioms raw21_chunk_evidence_4567

def raw21ChunkInput4568 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j']
theorem raw21_chunk_checked_4568 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4568 raw21ChunkInput4568=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4568 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4568 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4568 [] raw21_chunk_checked_4568
#print axioms raw21_chunk_evidence_4568

def raw21ChunkInput4569 : List Char := ['C','G','2','3','4','5','6','z','y','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_4569 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4569 raw21ChunkInput4569=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4569 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4569 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4569 [] raw21_chunk_checked_4569
#print axioms raw21_chunk_evidence_4569

def raw21ChunkInput4570 : List Char := ['C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4570 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4570 raw21ChunkInput4570=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4570 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4570 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4570 [] raw21_chunk_checked_4570
#print axioms raw21_chunk_evidence_4570

end FullTurnCertificate
