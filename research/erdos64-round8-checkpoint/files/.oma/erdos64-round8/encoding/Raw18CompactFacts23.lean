import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup23 : List (PooledRefinementJob 44) := [raw18CompactJob753,raw18CompactJob762,raw18CompactJob765,raw18CompactJob767]
theorem raw18_compact_checked_23 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup23=true := by decide +kernel
#print axioms raw18_compact_checked_23
end FullTurnCertificate
