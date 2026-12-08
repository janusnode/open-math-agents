import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup48 : List (PooledRefinementJob 51) := [raw21CompactJob214,raw21CompactJob215,raw21CompactJob216,raw21CompactJob217]
theorem raw21_compact_checked_48 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup48=true := by decide +kernel
#print axioms raw21_compact_checked_48
end FullTurnCertificate
