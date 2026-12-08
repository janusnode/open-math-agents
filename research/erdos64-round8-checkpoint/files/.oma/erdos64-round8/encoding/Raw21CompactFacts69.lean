import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup69 : List (PooledRefinementJob 51) := [raw21CompactJob421,raw21CompactJob466,raw21CompactJob520,raw21CompactJob554]
theorem raw21_compact_checked_69 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup69=true := by decide +kernel
#print axioms raw21_compact_checked_69
end FullTurnCertificate
