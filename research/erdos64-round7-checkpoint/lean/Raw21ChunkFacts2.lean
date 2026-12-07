import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput17 : List Char := ['C','W','0','1','2','3','4','5','-','z','y','x','w','o','N','M','L','Q','R','S','T','G','H','I','J','U','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_17 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode17 raw21ChunkInput17=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_17 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode17 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput17 [] raw21_chunk_checked_17
#print axioms raw21_chunk_evidence_17

def raw21ChunkInput18 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_18 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode18 raw21ChunkInput18=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_18 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode18 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput18 [] raw21_chunk_checked_18
#print axioms raw21_chunk_evidence_18

def raw21ChunkInput19 : List Char := ['O','D','n','m','l','s','h','4','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_19 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode19 raw21ChunkInput19=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_19 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode19 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput19 [] raw21_chunk_checked_19
#print axioms raw21_chunk_evidence_19

def raw21ChunkInput20 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_20 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode20 raw21ChunkInput20=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_20 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode20 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput20 [] raw21_chunk_checked_20
#print axioms raw21_chunk_evidence_20

end FullTurnCertificate
