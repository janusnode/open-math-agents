import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup21 : List (PooledRefinementJob 44) := [raw18CompactJob689,raw18CompactJob695,raw18CompactJob701,raw18CompactJob707]
theorem raw18_compact_checked_21 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup21=true := by decide +kernel
#print axioms raw18_compact_checked_21
end FullTurnCertificate
