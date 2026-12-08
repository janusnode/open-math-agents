import Raw18CompactBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw18_chunk_children_0 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport0 raw18ChunkNode0.assignment
      raw18ChunkRefFace0 (candidatePatterns raw18ChunkRefFace0.face raw18ChunkNode0.assignment)
      raw18ChunkNode0.children=true := by decide +kernel

theorem raw18_chunk_children_1 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport1 raw18ChunkNode1.assignment
      raw18ChunkRefFace1 (candidatePatterns raw18ChunkRefFace1.face raw18ChunkNode1.assignment)
      raw18ChunkNode1.children=true := by decide +kernel

theorem raw18_chunk_children_2 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport2 raw18ChunkNode2.assignment
      raw18ChunkRefFace2 (candidatePatterns raw18ChunkRefFace2.face raw18ChunkNode2.assignment)
      raw18ChunkNode2.children=true := by decide +kernel

theorem raw18_chunk_children_3 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport3 raw18ChunkNode3.assignment
      raw18ChunkRefFace3 (candidatePatterns raw18ChunkRefFace3.face raw18ChunkNode3.assignment)
      raw18ChunkNode3.children=true := by decide +kernel

theorem raw18_chunk_children_4 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode4.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode4.assignment)
      raw18ChunkNode4.children=true := by decide +kernel

theorem raw18_chunk_children_191 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode191.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode191.assignment)
      raw18ChunkNode191.children=true := by decide +kernel

theorem raw18_chunk_children_378 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport3 raw18ChunkNode378.assignment
      raw18ChunkRefFace3 (candidatePatterns raw18ChunkRefFace3.face raw18ChunkNode378.assignment)
      raw18ChunkNode378.children=true := by decide +kernel

theorem raw18_chunk_children_379 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode379.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode379.assignment)
      raw18ChunkNode379.children=true := by decide +kernel

theorem raw18_chunk_children_566 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode566.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode566.assignment)
      raw18ChunkNode566.children=true := by decide +kernel

end FullTurnCertificate
