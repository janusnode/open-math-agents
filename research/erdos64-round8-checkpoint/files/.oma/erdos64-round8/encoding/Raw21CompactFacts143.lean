import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup143 : List (PooledRefinementJob 51) := [raw21CompactJob3735,raw21CompactJob3736,raw21CompactJob3737,raw21CompactJob3738]
theorem raw21_compact_checked_143 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup143=true := by decide +kernel
#print axioms raw21_compact_checked_143
end FullTurnCertificate
