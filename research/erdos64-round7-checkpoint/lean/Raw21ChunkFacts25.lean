import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput110 : List Char := ['O','F','i','j','w','x','y','z','-','5','4','3','2','1','L','Q','R']
theorem raw21_chunk_checked_110 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode110 raw21ChunkInput110=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_110 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode110 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput110 [] raw21_chunk_checked_110
#print axioms raw21_chunk_evidence_110

def raw21ChunkInput111 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x']
theorem raw21_chunk_checked_111 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode111 raw21ChunkInput111=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_111 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode111 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput111 [] raw21_chunk_checked_111
#print axioms raw21_chunk_evidence_111

def raw21ChunkInput112 : List Char := ['O','F','m','l','w','x','y','z','-','5','6','7','P','O','N','o','n']
theorem raw21_chunk_checked_112 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode112 raw21ChunkInput112=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_112 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode112 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput112 [] raw21_chunk_checked_112
#print axioms raw21_chunk_evidence_112

def raw21ChunkInput113 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_113 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode113 raw21ChunkInput113=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_113 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode113 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput113 [] raw21_chunk_checked_113
#print axioms raw21_chunk_evidence_113

end FullTurnCertificate
