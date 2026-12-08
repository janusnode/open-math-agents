import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup173 : List (PooledRefinementJob 51) := [raw21CompactJob4948,raw21CompactJob4983,raw21CompactJob4996,raw21CompactJob5041]
theorem raw21_compact_checked_173 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup173=true := by decide +kernel
#print axioms raw21_compact_checked_173
end FullTurnCertificate
