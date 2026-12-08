import Raw18CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18CompactGroup10 : List (PooledRefinementJob 44) := [raw18CompactJob326,raw18CompactJob332,raw18CompactJob338,raw18CompactJob344]
theorem raw18_compact_checked_10 :
    checkPooledRefinementJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords
      raw18ChunkPrune raw18CompactGroup10=true := by decide +kernel
#print axioms raw18_compact_checked_10
end FullTurnCertificate
