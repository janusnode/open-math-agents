import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup19 : List (PooledRefinementJob 51) := [raw21CompactJob85,raw21CompactJob87,raw21CompactJob88,raw21CompactJob89]
theorem raw21_compact_checked_19 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup19=true := by decide +kernel
#print axioms raw21_compact_checked_19
end FullTurnCertificate
