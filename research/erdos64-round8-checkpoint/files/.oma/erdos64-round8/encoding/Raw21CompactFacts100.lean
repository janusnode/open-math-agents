import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup100 : List (PooledRefinementJob 51) := [raw21CompactJob3556,raw21CompactJob3557,raw21CompactJob3558,raw21CompactJob3559]
theorem raw21_compact_checked_100 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup100=true := by decide +kernel
#print axioms raw21_compact_checked_100
end FullTurnCertificate
