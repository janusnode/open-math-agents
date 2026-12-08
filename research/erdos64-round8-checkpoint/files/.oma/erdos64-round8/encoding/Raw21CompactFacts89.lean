import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup89 : List (PooledRefinementJob 51) := [raw21CompactJob3178,raw21CompactJob3183,raw21CompactJob3227,raw21CompactJob3267]
theorem raw21_compact_checked_89 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup89=true := by decide +kernel
#print axioms raw21_compact_checked_89
end FullTurnCertificate
