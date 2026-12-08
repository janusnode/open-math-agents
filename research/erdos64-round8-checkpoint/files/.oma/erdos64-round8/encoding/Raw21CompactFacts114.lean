import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup114 : List (PooledRefinementJob 51) := [raw21CompactJob3613,raw21CompactJob3614,raw21CompactJob3615,raw21CompactJob3616]
theorem raw21_compact_checked_114 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup114=true := by decide +kernel
#print axioms raw21_compact_checked_114
end FullTurnCertificate
