import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup0 : List (PooledRefinementJob 44) := [raw18CompactJob5,raw18CompactJob31,raw18CompactJob45,raw18CompactJob51]
theorem raw18_compact_checked_0 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup0=true := by decide +kernel
#print axioms raw18_compact_checked_0
end FullTurnCertificate
