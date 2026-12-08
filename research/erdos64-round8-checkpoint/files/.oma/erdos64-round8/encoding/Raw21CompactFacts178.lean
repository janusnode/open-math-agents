import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup178 : List (PooledRefinementJob 51) := [raw21CompactJob5358,raw21CompactJob5383,raw21CompactJob5406,raw21CompactJob5431]
theorem raw21_compact_checked_178 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup178=true := by decide +kernel
#print axioms raw21_compact_checked_178
end FullTurnCertificate
