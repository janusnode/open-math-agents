import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup59 : List (PooledRefinementJob 51) := [raw21CompactJob298,raw21CompactJob299,raw21CompactJob300,raw21CompactJob301]
theorem raw21_compact_checked_59 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup59=true := by decide +kernel
#print axioms raw21_compact_checked_59
end FullTurnCertificate
