import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup11 : List (PooledRefinementJob 51) := [raw21CompactJob53,raw21CompactJob54,raw21CompactJob55,raw21CompactJob56]
theorem raw21_compact_checked_11 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup11=true := by decide +kernel
#print axioms raw21_compact_checked_11
end FullTurnCertificate
