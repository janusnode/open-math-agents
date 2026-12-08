import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup61 : List (PooledRefinementJob 51) := [raw21CompactJob306,raw21CompactJob307,raw21CompactJob308,raw21CompactJob309]
theorem raw21_compact_checked_61 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup61=true := by decide +kernel
#print axioms raw21_compact_checked_61
end FullTurnCertificate
