import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput77 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_77 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode77 raw21ChunkInput77=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_77 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode77 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput77 [] raw21_chunk_checked_77
#print axioms raw21_chunk_evidence_77

def raw21ChunkInput78 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j']
theorem raw21_chunk_checked_78 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode78 raw21ChunkInput78=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_78 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode78 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput78 [] raw21_chunk_checked_78
#print axioms raw21_chunk_evidence_78

def raw21ChunkInput79 : List Char := ['C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_79 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode79 raw21ChunkInput79=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_79 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode79 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput79 [] raw21_chunk_checked_79
#print axioms raw21_chunk_evidence_79

def raw21ChunkInput80 : List Char := ['C','G','1','2','3','4','h','s','t','u','v','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_80 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode80 raw21ChunkInput80=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_80 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode80 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput80 [] raw21_chunk_checked_80
#print axioms raw21_chunk_evidence_80

end FullTurnCertificate
