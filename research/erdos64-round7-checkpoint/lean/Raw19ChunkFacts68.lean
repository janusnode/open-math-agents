import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput5180 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K']
theorem raw19_chunk_checked_5180 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5180 raw19ChunkInput5180=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5180 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5180 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5180 [] raw19_chunk_checked_5180
#print axioms raw19_chunk_evidence_5180

def raw19ChunkInput5200 : List Char := ['C','G','4','5','6','7','8','w','v','E','D','Y','Z','a','b','c','d','e','C','G','4','5','6','7','8','w','v','E','D','Y','Z','a','b','c','d','e','C','G','0','1','2','C','D','E','F','s','r','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','E','F','s','V','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_5200 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5200 raw19ChunkInput5200=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5200 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5200 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5200 [] raw19_chunk_checked_5200
#print axioms raw19_chunk_evidence_5200

def raw19ChunkInput5220 : List Char := ['O','D','v','F','E','D','C','2','3','4','5','6','7','8','w','O','D','v','F','E','D','C','2','3','4','5','6','7','8','w']
theorem raw19_chunk_checked_5220 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5220 raw19ChunkInput5220=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5220 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5220 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5220 [] raw19_chunk_checked_5220
#print axioms raw19_chunk_evidence_5220

def raw19ChunkInput5227 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','S','6','I','J','Q','r','s','H']
theorem raw19_chunk_checked_5227 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5227 raw19ChunkInput5227=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5227 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5227 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5227 [] raw19_chunk_checked_5227
#print axioms raw19_chunk_evidence_5227

end FullTurnCertificate
