import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4410 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','G','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','G','q','k','l','8']
theorem raw20_chunk_checked_4410 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4410 raw20ChunkInput4410=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4410 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4410 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4410 [] raw20_chunk_checked_4410
#print axioms raw20_chunk_evidence_4410

def raw20ChunkInput4417 : List Char := ['O','D','6','5','4','3','2','C','D','E','F','t','u','v','w','O','D','6','5','4','3','2','C','D','E','F','t','u','v','w']
theorem raw20_chunk_checked_4417 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4417 raw20ChunkInput4417=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4417 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4417 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4417 [] raw20_chunk_checked_4417
#print axioms raw20_chunk_evidence_4417

def raw20ChunkInput4424 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C','S','4','t','Q','J','I','S','4','t','Q','J','I']
theorem raw20_chunk_checked_4424 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4424 raw20ChunkInput4424=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4424 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4424 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4424 [] raw20_chunk_checked_4424
#print axioms raw20_chunk_evidence_4424

def raw20ChunkInput4436 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C']
theorem raw20_chunk_checked_4436 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4436 raw20ChunkInput4436=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4436 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4436 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4436 [] raw20_chunk_checked_4436
#print axioms raw20_chunk_evidence_4436

end FullTurnCertificate
