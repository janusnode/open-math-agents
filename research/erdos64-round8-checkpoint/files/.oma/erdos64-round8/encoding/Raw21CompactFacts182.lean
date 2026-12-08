import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup182 : List (PooledRefinementJob 51) := [raw21CompactJob5828,raw21CompactJob5860,raw21CompactJob5862,raw21CompactJob5909]
theorem raw21_compact_checked_182 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup182=true := by decide +kernel
#print axioms raw21_compact_checked_182
end FullTurnCertificate
