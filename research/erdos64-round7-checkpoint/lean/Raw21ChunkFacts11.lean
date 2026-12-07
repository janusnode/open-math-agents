import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput53 : List Char := ['C','G','1','2','3','4','h','s','t','u','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_53 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode53 raw21ChunkInput53=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_53 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode53 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput53 [] raw21_chunk_checked_53
#print axioms raw21_chunk_evidence_53

def raw21ChunkInput54 : List Char := ['C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_54 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode54 raw21ChunkInput54=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_54 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode54 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput54 [] raw21_chunk_checked_54
#print axioms raw21_chunk_evidence_54

def raw21ChunkInput55 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_55 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode55 raw21ChunkInput55=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_55 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode55 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput55 [] raw21_chunk_checked_55
#print axioms raw21_chunk_evidence_55

def raw21ChunkInput56 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_56 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode56 raw21ChunkInput56=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_56 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode56 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput56 [] raw21_chunk_checked_56
#print axioms raw21_chunk_evidence_56

end FullTurnCertificate
