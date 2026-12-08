import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup185 : List (PooledRefinementJob 51) := [raw21CompactJob6083,raw21CompactJob6167,raw21CompactJob6174,raw21CompactJob6181]
theorem raw21_compact_checked_185 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup185=true := by decide +kernel
#print axioms raw21_compact_checked_185
end FullTurnCertificate
