import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput234 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','l','m','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','k','l','m','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','n','m','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','X','W','V','l','k','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','F','j','i','R','Q','L','1','2','3','4','h','X','W','V','l','k','C','G','0','1','2','3','4','5','-','z','y','x','j','k','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','i','j','k','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','l','k','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','m','l','k','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','m','n','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','m','n','v','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','5','-','z','y','l','k','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','y','k','l','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','j','k','l','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','m','l','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','F','j','i','R','Q','L','1','2','3','4','h','X','W','V','v','k','C','G','0','1','2','3','4','5','-','z','y','i','j','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','k','j','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','k','j','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','m','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','m','w','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','k','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','k','w','v','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','i','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','i','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','x','w','v','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','x','w','v','V','U','J','K']
theorem raw21_chunk_checked_234 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode234 raw21ChunkInput234=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_234 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode234 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput234 [] raw21_chunk_checked_234
#print axioms raw21_chunk_evidence_234

def raw21ChunkInput275 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_275 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode275 raw21ChunkInput275=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_275 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode275 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput275 [] raw21_chunk_checked_275
#print axioms raw21_chunk_evidence_275

def raw21ChunkInput276 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','Y','Z','a','A','B']
theorem raw21_chunk_checked_276 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode276 raw21ChunkInput276=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_276 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode276 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput276 [] raw21_chunk_checked_276
#print axioms raw21_chunk_evidence_276

def raw21ChunkInput277 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','Y','Z','a','A','B']
theorem raw21_chunk_checked_277 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode277 raw21ChunkInput277=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_277 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode277 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput277 [] raw21_chunk_checked_277
#print axioms raw21_chunk_evidence_277

end FullTurnCertificate
