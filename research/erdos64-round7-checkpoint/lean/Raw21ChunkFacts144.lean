import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3739 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','m','l','x','V','U','J','K']
theorem raw21_chunk_checked_3739 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3739 raw21ChunkInput3739=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3739 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3739 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3739 [] raw21_chunk_checked_3739
#print axioms raw21_chunk_evidence_3739

def raw21ChunkInput3740 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','m','l','k','V','U','J','K']
theorem raw21_chunk_checked_3740 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3740 raw21ChunkInput3740=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3740 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3740 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3740 [] raw21_chunk_checked_3740
#print axioms raw21_chunk_evidence_3740

def raw21ChunkInput3741 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','m','n','x','V','U','J','K']
theorem raw21_chunk_checked_3741 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3741 raw21ChunkInput3741=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3741 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3741 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3741 [] raw21_chunk_checked_3741
#print axioms raw21_chunk_evidence_3741

def raw21ChunkInput3742 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k']
theorem raw21_chunk_checked_3742 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3742 raw21ChunkInput3742=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3742 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3742 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3742 [] raw21_chunk_checked_3742
#print axioms raw21_chunk_evidence_3742

end FullTurnCertificate
