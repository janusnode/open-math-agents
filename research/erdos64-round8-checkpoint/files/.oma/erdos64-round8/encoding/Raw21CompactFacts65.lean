import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup65 : List (PooledRefinementJob 51) := [raw21CompactJob322,raw21CompactJob323,raw21CompactJob324,raw21CompactJob325]
theorem raw21_compact_checked_65 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup65=true := by decide +kernel
#print axioms raw21_compact_checked_65
end FullTurnCertificate
