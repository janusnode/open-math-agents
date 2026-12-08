import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup29 : List (PooledRefinementJob 51) := [raw21CompactJob126,raw21CompactJob127,raw21CompactJob128,raw21CompactJob129]
theorem raw21_compact_checked_29 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup29=true := by decide +kernel
#print axioms raw21_compact_checked_29
end FullTurnCertificate
