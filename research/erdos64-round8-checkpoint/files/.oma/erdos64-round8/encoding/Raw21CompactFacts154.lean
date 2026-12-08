import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup154 : List (PooledRefinementJob 51) := [raw21CompactJob4200,raw21CompactJob4213,raw21CompactJob4234,raw21CompactJob4245]
theorem raw21_compact_checked_154 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup154=true := by decide +kernel
#print axioms raw21_compact_checked_154
end FullTurnCertificate
