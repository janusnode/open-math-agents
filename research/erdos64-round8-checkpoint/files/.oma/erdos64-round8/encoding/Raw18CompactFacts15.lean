import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup15 : List (PooledRefinementJob 44) := [raw18CompactJob496,raw18CompactJob502,raw18CompactJob508,raw18CompactJob514]
theorem raw18_compact_checked_15 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup15=true := by decide +kernel
#print axioms raw18_compact_checked_15
end FullTurnCertificate
