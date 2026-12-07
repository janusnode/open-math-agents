import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3723 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3723 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3723 raw21ChunkInput3723=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3723 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3723 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3723 [] raw21_chunk_checked_3723
#print axioms raw21_chunk_evidence_3723

def raw21ChunkInput3724 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3724 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3724 raw21ChunkInput3724=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3724 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3724 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3724 [] raw21_chunk_checked_3724
#print axioms raw21_chunk_evidence_3724

def raw21ChunkInput3725 : List Char := ['C','G','0','1','2','3','4','h','g','t','l','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3725 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3725 raw21ChunkInput3725=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3725 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3725 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3725 [] raw21_chunk_checked_3725
#print axioms raw21_chunk_evidence_3725

def raw21ChunkInput3726 : List Char := ['C','G','0','1','2','3','4','h','g','t','l','k','j','x','V','U','J','K']
theorem raw21_chunk_checked_3726 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3726 raw21ChunkInput3726=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3726 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3726 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3726 [] raw21_chunk_checked_3726
#print axioms raw21_chunk_evidence_3726

end FullTurnCertificate
