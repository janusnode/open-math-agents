import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup152 : List (PooledRefinementJob 51) := [raw21CompactJob4083,raw21CompactJob4120,raw21CompactJob4139,raw21CompactJob4152]
theorem raw21_compact_checked_152 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup152=true := by decide +kernel
#print axioms raw21_compact_checked_152
end FullTurnCertificate
