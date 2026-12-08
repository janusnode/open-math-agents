import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup3 : List (PooledRefinementJob 51) := [raw21CompactJob21,raw21CompactJob22,raw21CompactJob23,raw21CompactJob24]
theorem raw21_compact_checked_3 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup3=true := by decide +kernel
#print axioms raw21_compact_checked_3
end FullTurnCertificate
