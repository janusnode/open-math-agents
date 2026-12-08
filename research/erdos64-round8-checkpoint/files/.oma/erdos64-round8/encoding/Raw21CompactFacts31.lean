import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup31 : List (PooledRefinementJob 51) := [raw21CompactJob134,raw21CompactJob135,raw21CompactJob136,raw21CompactJob137]
theorem raw21_compact_checked_31 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup31=true := by decide +kernel
#print axioms raw21_compact_checked_31
end FullTurnCertificate
