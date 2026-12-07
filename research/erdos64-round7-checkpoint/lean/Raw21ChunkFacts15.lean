import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput69 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_69 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode69 raw21ChunkInput69=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_69 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode69 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput69 [] raw21_chunk_checked_69
#print axioms raw21_chunk_evidence_69

def raw21ChunkInput70 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','s','t','u','v','k']
theorem raw21_chunk_checked_70 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode70 raw21ChunkInput70=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_70 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode70 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput70 [] raw21_chunk_checked_70
#print axioms raw21_chunk_evidence_70

def raw21ChunkInput71 : List Char := ['C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_71 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode71 raw21ChunkInput71=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_71 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode71 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput71 [] raw21_chunk_checked_71
#print axioms raw21_chunk_evidence_71

def raw21ChunkInput72 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_72 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode72 raw21ChunkInput72=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_72 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode72 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput72 [] raw21_chunk_checked_72
#print axioms raw21_chunk_evidence_72

end FullTurnCertificate
