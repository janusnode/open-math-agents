import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup191 : List (PooledRefinementJob 51) := [raw21CompactJob6506,raw21CompactJob6542,raw21CompactJob6604]
theorem raw21_compact_checked_191 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup191=true := by decide +kernel
#print axioms raw21_compact_checked_191
end FullTurnCertificate
