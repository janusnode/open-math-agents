import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup73 : List (PooledRefinementJob 51) := [raw21CompactJob1050,raw21CompactJob1101,raw21CompactJob1154,raw21CompactJob1183]
theorem raw21_compact_checked_73 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup73=true := by decide +kernel
#print axioms raw21_compact_checked_73
end FullTurnCertificate
