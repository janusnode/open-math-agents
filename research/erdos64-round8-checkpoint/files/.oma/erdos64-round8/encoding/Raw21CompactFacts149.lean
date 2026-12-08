import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup149 : List (PooledRefinementJob 51) := [raw21CompactJob3794,raw21CompactJob3811,raw21CompactJob3824,raw21CompactJob3847]
theorem raw21_compact_checked_149 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup149=true := by decide +kernel
#print axioms raw21_compact_checked_149
end FullTurnCertificate
