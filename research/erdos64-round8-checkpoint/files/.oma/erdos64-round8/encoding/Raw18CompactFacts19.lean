import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup19 : List (PooledRefinementJob 44) := [raw18CompactJob643,raw18CompactJob649,raw18CompactJob655,raw18CompactJob661]
theorem raw18_compact_checked_19 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup19=true := by decide +kernel
#print axioms raw18_compact_checked_19
end FullTurnCertificate
