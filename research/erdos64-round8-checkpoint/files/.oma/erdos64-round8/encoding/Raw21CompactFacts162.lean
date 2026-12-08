import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup162 : List (PooledRefinementJob 51) := [raw21CompactJob4543,raw21CompactJob4544,raw21CompactJob4545,raw21CompactJob4546]
theorem raw21_compact_checked_162 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup162=true := by decide +kernel
#print axioms raw21_compact_checked_162
end FullTurnCertificate
