import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4543 : List Char := ['S','A','y','x','w','o','N','O','P','7','6','z']
theorem raw21_chunk_checked_4543 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4543 raw21ChunkInput4543=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4543 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4543 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4543 [] raw21_chunk_checked_4543
#print axioms raw21_chunk_evidence_4543

def raw21ChunkInput4544 : List Char := ['O','D','P','O','N','o','n','m','l','w','x','y','z','6','7']
theorem raw21_chunk_checked_4544 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4544 raw21ChunkInput4544=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4544 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4544 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4544 [] raw21_chunk_checked_4544
#print axioms raw21_chunk_evidence_4544

def raw21ChunkInput4545 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_4545 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4545 raw21ChunkInput4545=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4545 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4545 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4545 [] raw21_chunk_checked_4545
#print axioms raw21_chunk_evidence_4545

def raw21ChunkInput4546 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4546 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4546 raw21ChunkInput4546=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4546 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4546 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4546 [] raw21_chunk_checked_4546
#print axioms raw21_chunk_evidence_4546

end FullTurnCertificate
