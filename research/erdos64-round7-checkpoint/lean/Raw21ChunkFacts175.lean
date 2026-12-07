import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5138 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','k','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z']
theorem raw21_chunk_checked_5138 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5138 raw21ChunkInput5138=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5138 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5138 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5138 [] raw21_chunk_checked_5138
#print axioms raw21_chunk_evidence_5138

def raw21ChunkInput5149 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K']
theorem raw21_chunk_checked_5149 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5149 raw21ChunkInput5149=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5149 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5149 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5149 [] raw21_chunk_checked_5149
#print axioms raw21_chunk_evidence_5149

def raw21ChunkInput5172 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','j','k','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','j','k','V','U','J','K']
theorem raw21_chunk_checked_5172 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5172 raw21ChunkInput5172=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5172 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5172 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5172 [] raw21_chunk_checked_5172
#print axioms raw21_chunk_evidence_5172

def raw21ChunkInput5183 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','x','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','l','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','l','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','k','j','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','k','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','j','i','w','Y','Z','a','A','B']
theorem raw21_chunk_checked_5183 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5183 raw21ChunkInput5183=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5183 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5183 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5183 [] raw21_chunk_checked_5183
#print axioms raw21_chunk_evidence_5183

end FullTurnCertificate
