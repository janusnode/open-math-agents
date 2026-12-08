import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup20 : List (PooledRefinementJob 44) := [raw18CompactJob667,raw18CompactJob673,raw18CompactJob677,raw18CompactJob683]
theorem raw18_compact_checked_20 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup20=true := by decide +kernel
#print axioms raw18_compact_checked_20
end FullTurnCertificate
