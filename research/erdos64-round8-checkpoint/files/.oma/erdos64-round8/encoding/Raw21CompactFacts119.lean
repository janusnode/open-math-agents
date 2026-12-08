import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup119 : List (PooledRefinementJob 51) := [raw21CompactJob3633,raw21CompactJob3634,raw21CompactJob3635,raw21CompactJob3636]
theorem raw21_compact_checked_119 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup119=true := by decide +kernel
#print axioms raw21_compact_checked_119
end FullTurnCertificate
