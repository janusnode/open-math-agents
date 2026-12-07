import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3694 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','k','l','m','V','U','J','K']
theorem raw21_chunk_checked_3694 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3694 raw21ChunkInput3694=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3694 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3694 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3694 [] raw21_chunk_checked_3694
#print axioms raw21_chunk_evidence_3694

def raw21ChunkInput3695 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_3695 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3695 raw21ChunkInput3695=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3695 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3695 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3695 [] raw21_chunk_checked_3695
#print axioms raw21_chunk_evidence_3695

def raw21ChunkInput3696 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_3696 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3696 raw21ChunkInput3696=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3696 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3696 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3696 [] raw21_chunk_checked_3696
#print axioms raw21_chunk_evidence_3696

def raw21ChunkInput3697 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','i','j','x','V','U','J','K']
theorem raw21_chunk_checked_3697 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3697 raw21ChunkInput3697=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3697 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3697 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3697 [] raw21_chunk_checked_3697
#print axioms raw21_chunk_evidence_3697

end FullTurnCertificate
