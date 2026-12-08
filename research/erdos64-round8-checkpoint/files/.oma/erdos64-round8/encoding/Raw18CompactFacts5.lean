import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup5 : List (PooledRefinementJob 44) := [raw18CompactJob157,raw18CompactJob163,raw18CompactJob177,raw18CompactJob192]
theorem raw18_compact_checked_5 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup5=true := by decide +kernel
#print axioms raw18_compact_checked_5
end FullTurnCertificate
