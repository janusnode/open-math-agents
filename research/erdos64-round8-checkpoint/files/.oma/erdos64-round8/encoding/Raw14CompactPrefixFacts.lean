import Raw14CompactBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw14_chunk_children_0 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport0 raw14ChunkNode0.assignment
      raw14ChunkRefFace0 (candidatePatterns raw14ChunkRefFace0.face raw14ChunkNode0.assignment)
      raw14ChunkNode0.children=true := by decide +kernel

theorem raw14_chunk_children_1 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport1 raw14ChunkNode1.assignment
      raw14ChunkRefFace1 (candidatePatterns raw14ChunkRefFace1.face raw14ChunkNode1.assignment)
      raw14ChunkNode1.children=true := by decide +kernel

theorem raw14_chunk_children_2 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport2 raw14ChunkNode2.assignment
      raw14ChunkRefFace2 (candidatePatterns raw14ChunkRefFace2.face raw14ChunkNode2.assignment)
      raw14ChunkNode2.children=true := by decide +kernel

theorem raw14_chunk_children_3 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport3 raw14ChunkNode3.assignment
      raw14ChunkRefFace3 (candidatePatterns raw14ChunkRefFace3.face raw14ChunkNode3.assignment)
      raw14ChunkNode3.children=true := by decide +kernel

theorem raw14_chunk_children_1050 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport1 raw14ChunkNode1050.assignment
      raw14ChunkRefFace1 (candidatePatterns raw14ChunkRefFace1.face raw14ChunkNode1050.assignment)
      raw14ChunkNode1050.children=true := by decide +kernel

theorem raw14_chunk_children_1051 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport2 raw14ChunkNode1051.assignment
      raw14ChunkRefFace2 (candidatePatterns raw14ChunkRefFace2.face raw14ChunkNode1051.assignment)
      raw14ChunkNode1051.children=true := by decide +kernel

theorem raw14_chunk_children_1052 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport3 raw14ChunkNode1052.assignment
      raw14ChunkRefFace3 (candidatePatterns raw14ChunkRefFace3.face raw14ChunkNode1052.assignment)
      raw14ChunkNode1052.children=true := by decide +kernel

end FullTurnCertificate
