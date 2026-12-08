import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup86 : List (PooledRefinementJob 51) := [raw21CompactJob2783,raw21CompactJob2826,raw21CompactJob2865,raw21CompactJob2888]
theorem raw21_compact_checked_86 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup86=true := by decide +kernel
#print axioms raw21_compact_checked_86
end FullTurnCertificate
