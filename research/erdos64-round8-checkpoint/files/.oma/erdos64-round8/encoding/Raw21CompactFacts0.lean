import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup0 : List (PooledRefinementJob 51) := [raw21CompactJob9,raw21CompactJob10,raw21CompactJob11,raw21CompactJob12]
theorem raw21_compact_checked_0 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup0=true := by decide +kernel
#print axioms raw21_compact_checked_0
end FullTurnCertificate
