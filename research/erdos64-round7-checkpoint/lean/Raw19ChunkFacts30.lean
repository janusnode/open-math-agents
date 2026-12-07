import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2323 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','q','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q','O','D','M','N','O','P','w','v','R','Q','J','K','0','1','L','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2323 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2323 raw19ChunkInput2323=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2323 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2323 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2323 [] raw19_chunk_checked_2323
#print axioms raw19_chunk_evidence_2323

def raw19ChunkInput2335 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','q','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2335 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2335 raw19ChunkInput2335=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2335 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2335 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2335 [] raw19_chunk_checked_2335
#print axioms raw19_chunk_evidence_2335

def raw19ChunkInput2344 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','q','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2344 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2344 raw19ChunkInput2344=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2344 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2344 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2344 [] raw19_chunk_checked_2344
#print axioms raw19_chunk_evidence_2344

def raw19ChunkInput2353 : List Char := ['D','J','I','K','Q','q','D','J','I','K','Q','q','C','G','2','3','4','5','6','l','p','Q','J','I','H','G','F','E','D','C','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K']
theorem raw19_chunk_checked_2353 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2353 raw19ChunkInput2353=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2353 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2353 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2353 [] raw19_chunk_checked_2353
#print axioms raw19_chunk_evidence_2353

end FullTurnCertificate
