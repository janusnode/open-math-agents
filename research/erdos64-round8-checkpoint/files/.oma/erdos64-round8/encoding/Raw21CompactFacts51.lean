import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup51 : List (PooledRefinementJob 51) := [raw21CompactJob226,raw21CompactJob227,raw21CompactJob228,raw21CompactJob229]
theorem raw21_compact_checked_51 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup51=true := by decide +kernel
#print axioms raw21_compact_checked_51
end FullTurnCertificate
