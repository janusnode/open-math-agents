import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput57 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_57 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode57 raw21ChunkInput57=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_57 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode57 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput57 [] raw21_chunk_checked_57
#print axioms raw21_chunk_evidence_57

def raw21ChunkInput58 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_58 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode58 raw21ChunkInput58=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_58 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode58 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput58 [] raw21_chunk_checked_58
#print axioms raw21_chunk_evidence_58

def raw21ChunkInput59 : List Char := ['O','D','n','m','l','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_59 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode59 raw21ChunkInput59=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_59 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode59 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput59 [] raw21_chunk_checked_59
#print axioms raw21_chunk_evidence_59

def raw21ChunkInput60 : List Char := ['C','G','2','3','4','h','s','t','u','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_60 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode60 raw21ChunkInput60=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_60 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode60 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput60 [] raw21_chunk_checked_60
#print axioms raw21_chunk_evidence_60

end FullTurnCertificate
