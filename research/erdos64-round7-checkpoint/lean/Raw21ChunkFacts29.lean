import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput126 : List Char := ['O','D','n','m','x','y','z','-','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_126 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode126 raw21ChunkInput126=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_126 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode126 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput126 [] raw21_chunk_checked_126
#print axioms raw21_chunk_evidence_126

def raw21ChunkInput127 : List Char := ['C','G','1','2','3','4','h','g','t','u','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_127 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode127 raw21ChunkInput127=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_127 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode127 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput127 [] raw21_chunk_checked_127
#print axioms raw21_chunk_evidence_127

def raw21ChunkInput128 : List Char := ['C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_128 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode128 raw21ChunkInput128=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_128 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode128 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput128 [] raw21_chunk_checked_128
#print axioms raw21_chunk_evidence_128

def raw21ChunkInput129 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_129 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode129 raw21ChunkInput129=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_129 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode129 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput129 [] raw21_chunk_checked_129
#print axioms raw21_chunk_evidence_129

end FullTurnCertificate
