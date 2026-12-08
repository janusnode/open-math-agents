import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup11 : List (PooledRefinementJob 44) := [raw18CompactJob350,raw18CompactJob364,raw18CompactJob380,raw18CompactJob406]
theorem raw18_compact_checked_11 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup11=true := by decide +kernel
#print axioms raw18_compact_checked_11
end FullTurnCertificate
