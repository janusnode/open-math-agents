import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5272 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','l','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','6','z','y','j','C','G','0','1','2','3','4','5','6','z','y','i','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','k','j','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','w','W','V','U','J','K']
theorem raw21_chunk_checked_5272 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5272 raw21ChunkInput5272=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5272 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5272 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5272 [] raw21_chunk_checked_5272
#print axioms raw21_chunk_evidence_5272

def raw21ChunkInput5295 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K']
theorem raw21_chunk_checked_5295 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5295 raw21ChunkInput5295=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5295 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5295 [] raw21_chunk_checked_5295
#print axioms raw21_chunk_evidence_5295

def raw21ChunkInput5308 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K']
theorem raw21_chunk_checked_5308 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5308 raw21ChunkInput5308=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5308 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5308 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5308 [] raw21_chunk_checked_5308
#print axioms raw21_chunk_evidence_5308

def raw21ChunkInput5335 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5335 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5335 raw21ChunkInput5335=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5335 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5335 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5335 [] raw21_chunk_checked_5335
#print axioms raw21_chunk_evidence_5335

end FullTurnCertificate
