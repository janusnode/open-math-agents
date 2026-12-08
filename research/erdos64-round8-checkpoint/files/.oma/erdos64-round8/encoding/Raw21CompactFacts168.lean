import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup168 : List (PooledRefinementJob 51) := [raw21CompactJob4567,raw21CompactJob4568,raw21CompactJob4569,raw21CompactJob4570]
theorem raw21_compact_checked_168 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup168=true := by decide +kernel
#print axioms raw21_compact_checked_168
end FullTurnCertificate
