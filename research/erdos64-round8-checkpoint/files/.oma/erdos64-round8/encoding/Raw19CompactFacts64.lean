import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup64 : List (PooledRefinementJob 48) := [raw19CompactJob4940,raw19CompactJob4951,raw19CompactJob4962,raw19CompactJob4973]
theorem raw19_compact_checked_64 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup64=true := by decide +kernel
#print axioms raw19_compact_checked_64
end FullTurnCertificate
