import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput286 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','k','j']
theorem raw21_chunk_checked_286 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode286 raw21ChunkInput286=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_286 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode286 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput286 [] raw21_chunk_checked_286
#print axioms raw21_chunk_evidence_286

def raw21ChunkInput287 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x']
theorem raw21_chunk_checked_287 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode287 raw21ChunkInput287=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_287 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode287 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput287 [] raw21_chunk_checked_287
#print axioms raw21_chunk_evidence_287

def raw21ChunkInput288 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','k','j']
theorem raw21_chunk_checked_288 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode288 raw21ChunkInput288=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_288 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode288 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput288 [] raw21_chunk_checked_288
#print axioms raw21_chunk_evidence_288

def raw21ChunkInput289 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','k','j']
theorem raw21_chunk_checked_289 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode289 raw21ChunkInput289=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_289 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode289 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput289 [] raw21_chunk_checked_289
#print axioms raw21_chunk_evidence_289

end FullTurnCertificate
