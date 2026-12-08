import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup5 : List (PooledRefinementJob 51) := [raw21CompactJob29,raw21CompactJob30,raw21CompactJob31,raw21CompactJob32]
theorem raw21_compact_checked_5 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup5=true := by decide +kernel
#print axioms raw21_compact_checked_5
end FullTurnCertificate
