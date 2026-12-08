import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup157 : List (PooledRefinementJob 51) := [raw21CompactJob4419,raw21CompactJob4455,raw21CompactJob4525,raw21CompactJob4526]
theorem raw21_compact_checked_157 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup157=true := by decide +kernel
#print axioms raw21_compact_checked_157
end FullTurnCertificate
