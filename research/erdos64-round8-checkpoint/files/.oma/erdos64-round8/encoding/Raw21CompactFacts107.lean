import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup107 : List (PooledRefinementJob 51) := [raw21CompactJob3584,raw21CompactJob3586,raw21CompactJob3587,raw21CompactJob3588]
theorem raw21_compact_checked_107 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup107=true := by decide +kernel
#print axioms raw21_compact_checked_107
end FullTurnCertificate
