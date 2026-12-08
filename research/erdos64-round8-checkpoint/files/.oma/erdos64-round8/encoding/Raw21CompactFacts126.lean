import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup126 : List (PooledRefinementJob 51) := [raw21CompactJob3666,raw21CompactJob3667,raw21CompactJob3668,raw21CompactJob3669]
theorem raw21_compact_checked_126 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup126=true := by decide +kernel
#print axioms raw21_compact_checked_126
end FullTurnCertificate
