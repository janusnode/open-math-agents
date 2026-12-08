import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup161 : List (PooledRefinementJob 51) := [raw21CompactJob4539,raw21CompactJob4540,raw21CompactJob4541,raw21CompactJob4542]
theorem raw21_compact_checked_161 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup161=true := by decide +kernel
#print axioms raw21_compact_checked_161
end FullTurnCertificate
