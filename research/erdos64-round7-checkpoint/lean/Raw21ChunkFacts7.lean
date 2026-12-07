import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput37 : List Char := ['O','D','R','i','x','y','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_37 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode37 raw21ChunkInput37=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_37 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode37 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput37 [] raw21_chunk_checked_37
#print axioms raw21_chunk_evidence_37

def raw21ChunkInput38 : List Char := ['O','F','7','P','O','N','o','n','m','l','w','x','y','z','-','5','6']
theorem raw21_chunk_checked_38 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode38 raw21ChunkInput38=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_38 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode38 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput38 [] raw21_chunk_checked_38
#print axioms raw21_chunk_evidence_38

def raw21ChunkInput39 : List Char := ['O','D','n','m','x','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_39 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode39 raw21ChunkInput39=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_39 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode39 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput39 [] raw21_chunk_checked_39
#print axioms raw21_chunk_evidence_39

def raw21ChunkInput40 : List Char := ['C','G','1','2','3','4','h','s','t','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_40 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode40 raw21ChunkInput40=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_40 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode40 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput40 [] raw21_chunk_checked_40
#print axioms raw21_chunk_evidence_40

end FullTurnCertificate
