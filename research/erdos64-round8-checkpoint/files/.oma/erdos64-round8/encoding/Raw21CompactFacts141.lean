import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup141 : List (PooledRefinementJob 51) := [raw21CompactJob3727,raw21CompactJob3728,raw21CompactJob3729,raw21CompactJob3730]
theorem raw21_compact_checked_141 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup141=true := by decide +kernel
#print axioms raw21_compact_checked_141
end FullTurnCertificate
