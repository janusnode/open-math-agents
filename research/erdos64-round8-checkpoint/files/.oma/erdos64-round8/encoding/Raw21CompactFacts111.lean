import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup111 : List (PooledRefinementJob 51) := [raw21CompactJob3601,raw21CompactJob3602,raw21CompactJob3603,raw21CompactJob3604]
theorem raw21_compact_checked_111 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup111=true := by decide +kernel
#print axioms raw21_compact_checked_111
end FullTurnCertificate
