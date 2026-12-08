import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup18 : List (PooledRefinementJob 44) := [raw18CompactJob613,raw18CompactJob627,raw18CompactJob633,raw18CompactJob639]
theorem raw18_compact_checked_18 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup18=true := by decide +kernel
#print axioms raw18_compact_checked_18
end FullTurnCertificate
