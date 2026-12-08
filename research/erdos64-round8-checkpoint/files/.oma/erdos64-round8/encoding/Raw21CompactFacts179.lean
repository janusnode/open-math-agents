import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup179 : List (PooledRefinementJob 51) := [raw21CompactJob5454,raw21CompactJob5481,raw21CompactJob5498,raw21CompactJob5517]
theorem raw21_compact_checked_179 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup179=true := by decide +kernel
#print axioms raw21_compact_checked_179
end FullTurnCertificate
