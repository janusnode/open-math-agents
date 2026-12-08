import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup13 : List (PooledRefinementJob 44) := [raw18CompactJob452,raw18CompactJob456,raw18CompactJob462,raw18CompactJob468]
theorem raw18_compact_checked_13 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup13=true := by decide +kernel
#print axioms raw18_compact_checked_13
end FullTurnCertificate
