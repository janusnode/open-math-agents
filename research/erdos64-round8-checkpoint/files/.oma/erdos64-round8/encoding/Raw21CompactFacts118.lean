import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup118 : List (PooledRefinementJob 51) := [raw21CompactJob3629,raw21CompactJob3630,raw21CompactJob3631,raw21CompactJob3632]
theorem raw21_compact_checked_118 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup118=true := by decide +kernel
#print axioms raw21_compact_checked_118
end FullTurnCertificate
