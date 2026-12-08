import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup4 : List (PooledRefinementJob 51) := [raw21CompactJob25,raw21CompactJob26,raw21CompactJob27,raw21CompactJob28]
theorem raw21_compact_checked_4 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup4=true := by decide +kernel
#print axioms raw21_compact_checked_4
end FullTurnCertificate
