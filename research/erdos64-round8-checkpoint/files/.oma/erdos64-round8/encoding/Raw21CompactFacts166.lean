import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup166 : List (PooledRefinementJob 51) := [raw21CompactJob4559,raw21CompactJob4560,raw21CompactJob4561,raw21CompactJob4562]
theorem raw21_compact_checked_166 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup166=true := by decide +kernel
#print axioms raw21_compact_checked_166
end FullTurnCertificate
