import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup104 : List (PooledRefinementJob 51) := [raw21CompactJob3572,raw21CompactJob3573,raw21CompactJob3574,raw21CompactJob3575]
theorem raw21_compact_checked_104 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup104=true := by decide +kernel
#print axioms raw21_compact_checked_104
end FullTurnCertificate
