import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup32 : List (PooledRefinementJob 51) := [raw21CompactJob138,raw21CompactJob139,raw21CompactJob140,raw21CompactJob141]
theorem raw21_compact_checked_32 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup32=true := by decide +kernel
#print axioms raw21_compact_checked_32
end FullTurnCertificate
