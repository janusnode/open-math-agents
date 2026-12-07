import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput33 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','x','y','z','-']
theorem raw21_chunk_checked_33 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode33 raw21ChunkInput33=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_33 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode33 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput33 [] raw21_chunk_checked_33
#print axioms raw21_chunk_evidence_33

def raw21ChunkInput34 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_34 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode34 raw21ChunkInput34=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_34 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode34 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput34 [] raw21_chunk_checked_34
#print axioms raw21_chunk_evidence_34

def raw21ChunkInput35 : List Char := ['C','W','0','1','2','3','4','5','6','7','P','O','N','o','n','m','l','t','s','h','g','f','e','d','c','b','D','E','F','G','H','I','J','K']
theorem raw21_chunk_checked_35 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode35 raw21ChunkInput35=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_35 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode35 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput35 [] raw21_chunk_checked_35
#print axioms raw21_chunk_evidence_35

def raw21ChunkInput36 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j']
theorem raw21_chunk_checked_36 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode36 raw21ChunkInput36=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_36 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode36 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput36 [] raw21_chunk_checked_36
#print axioms raw21_chunk_evidence_36

end FullTurnCertificate
