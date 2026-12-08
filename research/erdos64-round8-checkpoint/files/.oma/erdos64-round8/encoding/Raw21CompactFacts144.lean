import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup144 : List (PooledRefinementJob 51) := [raw21CompactJob3739,raw21CompactJob3740,raw21CompactJob3741,raw21CompactJob3742]
theorem raw21_compact_checked_144 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup144=true := by decide +kernel
#print axioms raw21_compact_checked_144
end FullTurnCertificate
