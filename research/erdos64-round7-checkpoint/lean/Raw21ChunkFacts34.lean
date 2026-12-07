import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput146 : List Char := ['C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_146 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode146 raw21ChunkInput146=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_146 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode146 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput146 [] raw21_chunk_checked_146
#print axioms raw21_chunk_evidence_146

def raw21ChunkInput147 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','k','l','z','-']
theorem raw21_chunk_checked_147 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode147 raw21ChunkInput147=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_147 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode147 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput147 [] raw21_chunk_checked_147
#print axioms raw21_chunk_evidence_147

def raw21ChunkInput148 : List Char := ['O','D','R','i','j','y','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_148 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode148 raw21ChunkInput148=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_148 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode148 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput148 [] raw21_chunk_checked_148
#print axioms raw21_chunk_evidence_148

def raw21ChunkInput149 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','u','v']
theorem raw21_chunk_checked_149 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode149 raw21ChunkInput149=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_149 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode149 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput149 [] raw21_chunk_checked_149
#print axioms raw21_chunk_evidence_149

end FullTurnCertificate
