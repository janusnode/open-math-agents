import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup17 : List (PooledRefinementJob 51) := [raw21CompactJob77,raw21CompactJob78,raw21CompactJob79,raw21CompactJob80]
theorem raw21_compact_checked_17 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup17=true := by decide +kernel
#print axioms raw21_compact_checked_17
end FullTurnCertificate
