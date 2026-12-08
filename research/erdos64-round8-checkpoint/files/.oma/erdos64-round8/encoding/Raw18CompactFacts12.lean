import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup12 : List (PooledRefinementJob 44) := [raw18CompactJob420,raw18CompactJob426,raw18CompactJob440,raw18CompactJob446]
theorem raw18_compact_checked_12 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup12=true := by decide +kernel
#print axioms raw18_compact_checked_12
end FullTurnCertificate
