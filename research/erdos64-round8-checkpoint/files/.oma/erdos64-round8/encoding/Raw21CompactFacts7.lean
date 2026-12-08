import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup7 : List (PooledRefinementJob 51) := [raw21CompactJob37,raw21CompactJob38,raw21CompactJob39,raw21CompactJob40]
theorem raw21_compact_checked_7 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup7=true := by decide +kernel
#print axioms raw21_compact_checked_7
end FullTurnCertificate
