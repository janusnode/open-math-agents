import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup1 : List (PooledRefinementJob 44) := [raw18CompactJob65,raw18CompactJob71,raw18CompactJob77,raw18CompactJob81]
theorem raw18_compact_checked_1 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup1=true := by decide +kernel
#print axioms raw18_compact_checked_1
end FullTurnCertificate
