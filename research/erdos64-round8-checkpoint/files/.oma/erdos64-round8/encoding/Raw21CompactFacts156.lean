import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup156 : List (PooledRefinementJob 51) := [raw21CompactJob4339,raw21CompactJob4356,raw21CompactJob4369,raw21CompactJob4394]
theorem raw21_compact_checked_156 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup156=true := by decide +kernel
#print axioms raw21_compact_checked_156
end FullTurnCertificate
