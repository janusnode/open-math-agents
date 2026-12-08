import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup2 : List (PooledRefinementJob 44) := [raw18CompactJob87,raw18CompactJob93,raw18CompactJob99,raw18CompactJob105]
theorem raw18_compact_checked_2 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup2=true := by decide +kernel
#print axioms raw18_compact_checked_2
end FullTurnCertificate
