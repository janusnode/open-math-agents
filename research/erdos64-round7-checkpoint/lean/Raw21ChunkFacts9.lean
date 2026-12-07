import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput45 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','u','n']
theorem raw21_chunk_checked_45 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode45 raw21ChunkInput45=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_45 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode45 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput45 [] raw21_chunk_checked_45
#print axioms raw21_chunk_evidence_45

def raw21ChunkInput46 : List Char := ['O','D','n','m','l','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_46 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode46 raw21ChunkInput46=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_46 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode46 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput46 [] raw21_chunk_checked_46
#print axioms raw21_chunk_evidence_46

def raw21ChunkInput47 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_47 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode47 raw21ChunkInput47=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_47 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode47 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput47 [] raw21_chunk_checked_47
#print axioms raw21_chunk_evidence_47

def raw21ChunkInput48 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_48 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode48 raw21ChunkInput48=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_48 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode48 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput48 [] raw21_chunk_checked_48
#print axioms raw21_chunk_evidence_48

end FullTurnCertificate
