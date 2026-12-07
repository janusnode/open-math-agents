import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput427 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','e','d','c','b','J','K']
theorem raw14_chunk_checked_427 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode427 raw14ChunkInput427=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_427 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode427 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput427 [] raw14_chunk_checked_427
#print axioms raw14_chunk_evidence_427

def raw14ChunkInput434 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','w','x','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','w','x','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','Y','X','W','V','x','f','g','h','A','B']
theorem raw14_chunk_checked_434 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode434 raw14ChunkInput434=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_434 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode434 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput434 [] raw14_chunk_checked_434
#print axioms raw14_chunk_evidence_434

def raw14ChunkInput444 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','w','x','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','w','x','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','Y','X','W','V','x','d','c','b','J','K']
theorem raw14_chunk_checked_444 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode444 raw14ChunkInput444=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_444 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode444 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput444 [] raw14_chunk_checked_444
#print axioms raw14_chunk_evidence_444

def raw14ChunkInput454 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','4','o','z','y','x','w','R','Q','P','O','N','M','L','C','G','0','B','T','S','R','k','j','i','D','E','F','G','H','I','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','Q','R','S','T','B','C','G','0','1','L','M','U','V','W','X','Y','Z','t','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','Q','R','w','x','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','Q','R','w','x','d','c','b','J','K']
theorem raw14_chunk_checked_454 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode454 raw14ChunkInput454=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_454 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode454 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput454 [] raw14_chunk_checked_454
#print axioms raw14_chunk_evidence_454

end FullTurnCertificate
