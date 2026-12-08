import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup7 : List (PooledRefinementJob 44) := [raw18CompactJob258,raw18CompactJob264,raw18CompactJob268,raw18CompactJob274]
theorem raw18_compact_checked_7 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup7=true := by decide +kernel
#print axioms raw18_compact_checked_7
end FullTurnCertificate
