import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup14 : List (PooledRefinementJob 44) := [raw18CompactJob474,raw18CompactJob480,raw18CompactJob486,raw18CompactJob490]
theorem raw18_compact_checked_14 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup14=true := by decide +kernel
#print axioms raw18_compact_checked_14
end FullTurnCertificate
