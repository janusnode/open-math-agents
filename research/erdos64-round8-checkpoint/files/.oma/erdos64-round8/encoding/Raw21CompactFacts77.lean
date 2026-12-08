import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup77 : List (PooledRefinementJob 51) := [raw21CompactJob1594,raw21CompactJob1619,raw21CompactJob1648,raw21CompactJob1701]
theorem raw21_compact_checked_77 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup77=true := by decide +kernel
#print axioms raw21_compact_checked_77
end FullTurnCertificate
