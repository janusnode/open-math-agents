import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput158 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_158 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode158 raw21ChunkInput158=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_158 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode158 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput158 [] raw21_chunk_checked_158
#print axioms raw21_chunk_evidence_158

def raw21ChunkInput159 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_159 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode159 raw21ChunkInput159=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_159 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode159 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput159 [] raw21_chunk_checked_159
#print axioms raw21_chunk_evidence_159

def raw21ChunkInput160 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','x','y','z','-','5','6','7','P','O','N','M','L','Q','R','S','T','G','H','I','J','K','C','G','1','2','3','4','h','g','f','e','d','c','m','n','o','N','M','L','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B','C','G','1','2','3','4','h','g','f','e','d','c','k','j','i','R','Q','L','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_160 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode160 raw21ChunkInput160=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_160 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode160 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput160 [] raw21_chunk_checked_160
#print axioms raw21_chunk_evidence_160

def raw21ChunkInput173 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_173 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode173 raw21ChunkInput173=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_173 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode173 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput173 [] raw21_chunk_checked_173
#print axioms raw21_chunk_evidence_173

end FullTurnCertificate
