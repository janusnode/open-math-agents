import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3711 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3711 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3711 raw21ChunkInput3711=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3711 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3711 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3711 [] raw21_chunk_checked_3711
#print axioms raw21_chunk_evidence_3711

def raw21ChunkInput3712 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3712 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3712 raw21ChunkInput3712=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3712 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3712 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3712 [] raw21_chunk_checked_3712
#print axioms raw21_chunk_evidence_3712

def raw21ChunkInput3713 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3713 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3713 raw21ChunkInput3713=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3713 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3713 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3713 [] raw21_chunk_checked_3713
#print axioms raw21_chunk_evidence_3713

def raw21ChunkInput3714 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3714 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3714 raw21ChunkInput3714=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3714 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3714 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3714 [] raw21_chunk_checked_3714
#print axioms raw21_chunk_evidence_3714

end FullTurnCertificate
