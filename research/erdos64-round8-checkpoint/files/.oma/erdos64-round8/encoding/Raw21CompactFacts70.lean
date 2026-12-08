import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup70 : List (PooledRefinementJob 51) := [raw21CompactJob588,raw21CompactJob618,raw21CompactJob659,raw21CompactJob700]
theorem raw21_compact_checked_70 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup70=true := by decide +kernel
#print axioms raw21_compact_checked_70
end FullTurnCertificate
