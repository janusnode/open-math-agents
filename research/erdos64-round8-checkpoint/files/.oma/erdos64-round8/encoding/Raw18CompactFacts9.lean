import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup9 : List (PooledRefinementJob 44) := [raw18CompactJob302,raw18CompactJob308,raw18CompactJob314,raw18CompactJob320]
theorem raw18_compact_checked_9 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup9=true := by decide +kernel
#print axioms raw18_compact_checked_9
end FullTurnCertificate
