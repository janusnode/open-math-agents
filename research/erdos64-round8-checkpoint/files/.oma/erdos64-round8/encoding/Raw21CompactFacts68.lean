import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup68 : List (PooledRefinementJob 51) := [raw21CompactJob334,raw21CompactJob335,raw21CompactJob336,raw21CompactJob376]
theorem raw21_compact_checked_68 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup68=true := by decide +kernel
#print axioms raw21_compact_checked_68
end FullTurnCertificate
