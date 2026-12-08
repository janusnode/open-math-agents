import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup63 : List (PooledRefinementJob 51) := [raw21CompactJob314,raw21CompactJob315,raw21CompactJob316,raw21CompactJob317]
theorem raw21_compact_checked_63 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup63=true := by decide +kernel
#print axioms raw21_compact_checked_63
end FullTurnCertificate
