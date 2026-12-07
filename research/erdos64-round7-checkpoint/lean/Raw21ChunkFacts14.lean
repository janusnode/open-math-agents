import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput65 : List Char := ['O','D','R','i','j','k','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_65 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode65 raw21ChunkInput65=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_65 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode65 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput65 [] raw21_chunk_checked_65
#print axioms raw21_chunk_evidence_65

def raw21ChunkInput66 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_66 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode66 raw21ChunkInput66=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_66 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode66 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput66 [] raw21_chunk_checked_66
#print axioms raw21_chunk_evidence_66

def raw21ChunkInput67 : List Char := ['C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_67 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode67 raw21ChunkInput67=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_67 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode67 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput67 [] raw21_chunk_checked_67
#print axioms raw21_chunk_evidence_67

def raw21ChunkInput68 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_68 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode68 raw21ChunkInput68=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_68 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode68 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput68 [] raw21_chunk_checked_68
#print axioms raw21_chunk_evidence_68

end FullTurnCertificate
