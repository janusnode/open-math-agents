import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup4 : List (PooledRefinementJob 44) := [raw18CompactJob133,raw18CompactJob139,raw18CompactJob145,raw18CompactJob151]
theorem raw18_compact_checked_4 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup4=true := by decide +kernel
#print axioms raw18_compact_checked_4
end FullTurnCertificate
