import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup2 : List (PooledRefinementJob 51) := [raw21CompactJob17,raw21CompactJob18,raw21CompactJob19,raw21CompactJob20]
theorem raw21_compact_checked_2 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup2=true := by decide +kernel
#print axioms raw21_compact_checked_2
end FullTurnCertificate
