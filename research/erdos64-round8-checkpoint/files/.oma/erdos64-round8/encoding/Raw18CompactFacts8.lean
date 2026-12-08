import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup8 : List (PooledRefinementJob 44) := [raw18CompactJob280,raw18CompactJob286,raw18CompactJob292,raw18CompactJob298]
theorem raw18_compact_checked_8 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup8=true := by decide +kernel
#print axioms raw18_compact_checked_8
end FullTurnCertificate
