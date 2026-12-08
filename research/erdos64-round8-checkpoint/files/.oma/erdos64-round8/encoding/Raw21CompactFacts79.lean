import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup79 : List (PooledRefinementJob 51) := [raw21CompactJob1828,raw21CompactJob1871,raw21CompactJob1898,raw21CompactJob1935]
theorem raw21_compact_checked_79 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup79=true := by decide +kernel
#print axioms raw21_compact_checked_79
end FullTurnCertificate
