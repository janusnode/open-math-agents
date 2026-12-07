import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput613 : List Char := ['C','G','0','1','L','M','N','s','r','q','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B']
theorem raw18_chunk_checked_613 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode613 raw18ChunkInput613=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_613 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode613 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput613 [] raw18_chunk_checked_613
#print axioms raw18_chunk_evidence_613

def raw18ChunkInput627 : List Char := ['C','G','0','1','L','M','N','s','r','q','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_627 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode627 raw18ChunkInput627=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_627 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode627 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput627 [] raw18_chunk_checked_627
#print axioms raw18_chunk_evidence_627

def raw18ChunkInput633 : List Char := ['C','G','0','B','A','a','Z','Y','n','m','R','S','T','G','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_633 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode633 raw18ChunkInput633=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_633 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode633 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput633 [] raw18_chunk_checked_633
#print axioms raw18_chunk_evidence_633

def raw18ChunkInput639 : List Char := ['C','G','0','B','A','9','8','7','P','O','N','s','r','W','V','U','J','K']
theorem raw18_chunk_checked_639 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode639 raw18ChunkInput639=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_639 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode639 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput639 [] raw18_chunk_checked_639
#print axioms raw18_chunk_evidence_639

end FullTurnCertificate
