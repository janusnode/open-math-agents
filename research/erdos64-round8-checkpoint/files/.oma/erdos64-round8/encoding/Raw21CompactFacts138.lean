import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup138 : List (PooledRefinementJob 51) := [raw21CompactJob3715,raw21CompactJob3716,raw21CompactJob3717,raw21CompactJob3718]
theorem raw21_compact_checked_138 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup138=true := by decide +kernel
#print axioms raw21_compact_checked_138
end FullTurnCertificate
