import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup72 : List (PooledRefinementJob 51) := [raw21CompactJob896,raw21CompactJob930,raw21CompactJob960,raw21CompactJob1005]
theorem raw21_compact_checked_72 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup72=true := by decide +kernel
#print axioms raw21_compact_checked_72
end FullTurnCertificate
