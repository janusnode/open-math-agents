import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup130 : List (PooledRefinementJob 51) := [raw21CompactJob3682,raw21CompactJob3683,raw21CompactJob3684,raw21CompactJob3685]
theorem raw21_compact_checked_130 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup130=true := by decide +kernel
#print axioms raw21_compact_checked_130
end FullTurnCertificate
