import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput77 : List Char := ['D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','h','g','f','t','s','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','f','g','h','A','B']
theorem raw14_chunk_checked_77 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode77 raw14ChunkInput77=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_77 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode77 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput77 [] raw14_chunk_checked_77
#print axioms raw14_chunk_evidence_77

def raw14ChunkInput84 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_84 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode84 raw14ChunkInput84=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_84 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode84 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput84 [] raw14_chunk_checked_84
#print axioms raw14_chunk_evidence_84

def raw14ChunkInput93 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_93 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode93 raw14ChunkInput93=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_93 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode93 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput93 [] raw14_chunk_checked_93
#print axioms raw14_chunk_evidence_93

def raw14ChunkInput100 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_100 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode100 raw14ChunkInput100=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_100 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode100 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput100 [] raw14_chunk_checked_100
#print axioms raw14_chunk_evidence_100

end FullTurnCertificate
