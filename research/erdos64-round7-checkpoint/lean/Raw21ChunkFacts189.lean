import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6337 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','s','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','T','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','G','F','v','Z','a','A','B']
theorem raw21_chunk_checked_6337 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6337 raw21ChunkInput6337=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6337 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6337 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6337 [] raw21_chunk_checked_6337
#print axioms raw21_chunk_evidence_6337

def raw21ChunkInput6368 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','s','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','H','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','H','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','H','G','F','v','Z','a','A','B']
theorem raw21_chunk_checked_6368 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6368 raw21ChunkInput6368=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6368 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6368 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6368 [] raw21_chunk_checked_6368
#print axioms raw21_chunk_evidence_6368

def raw21ChunkInput6399 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','z','y','H','O','D','I','J','K','0','1','2','3','4','5','6','z','y','H']
theorem raw21_chunk_checked_6399 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6399 raw21ChunkInput6399=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6399 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6399 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6399 [] raw21_chunk_checked_6399
#print axioms raw21_chunk_evidence_6399

def raw21ChunkInput6412 : List Char := ['C','G','1','2','3','4','5','6','z','y','I','H','G','T','S','R','Q','L','C','G','0','1','L','Q','R','i','j','k','l','m','u','v','H','I','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','n','v','H','I','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','n','v','H','I','J','K','C','G','1','2','3','4','5','6','z','y','I','H','G','T','S','R','Q','L','C','G','0','1','L','Q','R','i','j','k','l','m','n','v','H','I','J','K']
theorem raw21_chunk_checked_6412 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6412 raw21ChunkInput6412=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6412 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6412 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6412 [] raw21_chunk_checked_6412
#print axioms raw21_chunk_evidence_6412

end FullTurnCertificate
