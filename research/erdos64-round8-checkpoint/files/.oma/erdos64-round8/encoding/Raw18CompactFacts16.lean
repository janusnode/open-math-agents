import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup16 : List (PooledRefinementJob 44) := [raw18CompactJob520,raw18CompactJob526,raw18CompactJob532,raw18CompactJob538]
theorem raw18_compact_checked_16 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup16=true := by decide +kernel
#print axioms raw18_compact_checked_16
end FullTurnCertificate
