import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4480 : List Char := ['O','D','6','5','4','3','2','C','D','E','F','G','u','v','w','O','D','6','5','4','3','2','C','D','E','F','G','u','v','w']
theorem raw20_chunk_checked_4480 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4480 raw20ChunkInput4480=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4480 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4480 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4480 [] raw20_chunk_checked_4480
#print axioms raw20_chunk_evidence_4480

def raw20ChunkInput4487 : List Char := ['O','D','6','5','4','3','2','C','D','E','F','G','H','v','w','O','D','6','5','4','3','2','C','D','E','F','G','H','v','w']
theorem raw20_chunk_checked_4487 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4487 raw20ChunkInput4487=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4487 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4487 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4487 [] raw20_chunk_checked_4487
#print axioms raw20_chunk_evidence_4487

def raw20ChunkInput4494 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','G','F','E','D','C']
theorem raw20_chunk_checked_4494 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4494 raw20ChunkInput4494=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4494 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4494 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4494 [] raw20_chunk_checked_4494
#print axioms raw20_chunk_evidence_4494

def raw20ChunkInput4501 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','G','F','E','D','C']
theorem raw20_chunk_checked_4501 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4501 raw20ChunkInput4501=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4501 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4501 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4501 [] raw20_chunk_checked_4501
#print axioms raw20_chunk_evidence_4501

end FullTurnCertificate
