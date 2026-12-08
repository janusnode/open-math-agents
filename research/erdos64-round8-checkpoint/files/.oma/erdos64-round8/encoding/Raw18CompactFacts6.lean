import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup6 : List (PooledRefinementJob 44) := [raw18CompactJob218,raw18CompactJob232,raw18CompactJob238,raw18CompactJob252]
theorem raw18_compact_checked_6 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup6=true := by decide +kernel
#print axioms raw18_compact_checked_6
end FullTurnCertificate
