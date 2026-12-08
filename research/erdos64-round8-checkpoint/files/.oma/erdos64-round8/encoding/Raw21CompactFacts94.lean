import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup94 : List (PooledRefinementJob 51) := [raw21CompactJob3532,raw21CompactJob3533,raw21CompactJob3534,raw21CompactJob3535]
theorem raw21_compact_checked_94 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup94=true := by decide +kernel
#print axioms raw21_compact_checked_94
end FullTurnCertificate
