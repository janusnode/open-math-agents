import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup6 : List (PooledRefinementJob 51) := [raw21CompactJob33,raw21CompactJob34,raw21CompactJob35,raw21CompactJob36]
theorem raw21_compact_checked_6 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup6=true := by decide +kernel
#print axioms raw21_compact_checked_6
end FullTurnCertificate
