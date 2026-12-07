import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3747 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j']
theorem raw21_chunk_checked_3747 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3747 raw21ChunkInput3747=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3747 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3747 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3747 [] raw21_chunk_checked_3747
#print axioms raw21_chunk_evidence_3747

def raw21ChunkInput3748 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j']
theorem raw21_chunk_checked_3748 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3748 raw21ChunkInput3748=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3748 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3748 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3748 [] raw21_chunk_checked_3748
#print axioms raw21_chunk_evidence_3748

def raw21ChunkInput3749 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','i','j','x','V','U','J','K']
theorem raw21_chunk_checked_3749 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3749 raw21ChunkInput3749=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3749 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3749 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3749 [] raw21_chunk_checked_3749
#print axioms raw21_chunk_evidence_3749

def raw21ChunkInput3750 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','i','j','k','V','U','J','K']
theorem raw21_chunk_checked_3750 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3750 raw21ChunkInput3750=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3750 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3750 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3750 [] raw21_chunk_checked_3750
#print axioms raw21_chunk_evidence_3750

end FullTurnCertificate
