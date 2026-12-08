import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup3 : List (PooledRefinementJob 44) := [raw18CompactJob111,raw18CompactJob115,raw18CompactJob121,raw18CompactJob127]
theorem raw18_compact_checked_3 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup3=true := by decide +kernel
#print axioms raw18_compact_checked_3
end FullTurnCertificate
