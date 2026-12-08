import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup189 : List (PooledRefinementJob 51) := [raw21CompactJob6337,raw21CompactJob6368,raw21CompactJob6399,raw21CompactJob6412]
theorem raw21_compact_checked_189 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup189=true := by decide +kernel
#print axioms raw21_compact_checked_189
end FullTurnCertificate
