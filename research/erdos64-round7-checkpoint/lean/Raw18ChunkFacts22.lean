import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput713 : List Char := ['C','G','0','1','L','Q','R','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_713 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode713 raw18ChunkInput713=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_713 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode713 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput713 [] raw18_chunk_checked_713
#print axioms raw18_chunk_evidence_713

def raw18ChunkInput719 : List Char := ['C','G','0','1','L','Q','R','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_719 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode719 raw18ChunkInput719=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_719 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode719 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput719 [] raw18_chunk_checked_719
#print axioms raw18_chunk_evidence_719

def raw18ChunkInput725 : List Char := ['C','G','0','1','L','Q','R','m','n','o','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_725 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode725 raw18ChunkInput725=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_725 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode725 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput725 [] raw18_chunk_checked_725
#print axioms raw18_chunk_evidence_725

def raw18ChunkInput739 : List Char := ['C','G','0','1','L','Q','R','m','n','o','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_739 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode739 raw18ChunkInput739=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_739 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode739 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput739 [] raw18_chunk_checked_739
#print axioms raw18_chunk_evidence_739

end FullTurnCertificate
