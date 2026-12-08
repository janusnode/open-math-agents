import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup22 : List (PooledRefinementJob 44) := [raw18CompactJob713,raw18CompactJob719,raw18CompactJob725,raw18CompactJob739]
theorem raw18_compact_checked_22 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup22=true := by decide +kernel
#print axioms raw18_compact_checked_22
end FullTurnCertificate
