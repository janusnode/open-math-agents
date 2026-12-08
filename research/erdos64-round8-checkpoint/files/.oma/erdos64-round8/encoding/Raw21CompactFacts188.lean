import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup188 : List (PooledRefinementJob 51) := [raw21CompactJob6289,raw21CompactJob6302,raw21CompactJob6321,raw21CompactJob6332]
theorem raw21_compact_checked_188 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup188=true := by decide +kernel
#print axioms raw21_compact_checked_188
end FullTurnCertificate
