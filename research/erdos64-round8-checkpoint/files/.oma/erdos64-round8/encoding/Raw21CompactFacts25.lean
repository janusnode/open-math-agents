import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup25 : List (PooledRefinementJob 51) := [raw21CompactJob110,raw21CompactJob111,raw21CompactJob112,raw21CompactJob113]
theorem raw21_compact_checked_25 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup25=true := by decide +kernel
#print axioms raw21_compact_checked_25
end FullTurnCertificate
