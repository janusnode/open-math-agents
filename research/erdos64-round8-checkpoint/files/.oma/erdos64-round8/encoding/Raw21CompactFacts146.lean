import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup146 : List (PooledRefinementJob 51) := [raw21CompactJob3747,raw21CompactJob3748,raw21CompactJob3749,raw21CompactJob3750]
theorem raw21_compact_checked_146 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup146=true := by decide +kernel
#print axioms raw21_compact_checked_146
end FullTurnCertificate
