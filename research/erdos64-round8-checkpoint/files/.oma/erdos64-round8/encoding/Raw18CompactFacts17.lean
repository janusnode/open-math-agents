import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup17 : List (PooledRefinementJob 44) := [raw18CompactJob552,raw18CompactJob567,raw18CompactJob593,raw18CompactJob607]
theorem raw18_compact_checked_17 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup17=true := by decide +kernel
#print axioms raw18_compact_checked_17
end FullTurnCertificate
