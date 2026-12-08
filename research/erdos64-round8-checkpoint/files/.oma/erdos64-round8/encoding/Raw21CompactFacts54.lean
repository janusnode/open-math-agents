import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup54 : List (PooledRefinementJob 51) := [raw21CompactJob278,raw21CompactJob279,raw21CompactJob280,raw21CompactJob281]
theorem raw21_compact_checked_54 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup54=true := by decide +kernel
#print axioms raw21_compact_checked_54
end FullTurnCertificate
