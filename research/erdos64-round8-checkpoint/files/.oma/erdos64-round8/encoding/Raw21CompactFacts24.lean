import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup24 : List (PooledRefinementJob 51) := [raw21CompactJob106,raw21CompactJob107,raw21CompactJob108,raw21CompactJob109]
theorem raw21_compact_checked_24 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup24=true := by decide +kernel
#print axioms raw21_compact_checked_24
end FullTurnCertificate
