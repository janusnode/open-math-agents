import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup38 : List (PooledRefinementJob 51) := [raw21CompactJob174,raw21CompactJob175,raw21CompactJob176,raw21CompactJob177]
theorem raw21_compact_checked_38 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup38=true := by decide +kernel
#print axioms raw21_compact_checked_38
end FullTurnCertificate
