import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup37 : List (PooledRefinementJob 51) := [raw21CompactJob158,raw21CompactJob159,raw21CompactJob160,raw21CompactJob173]
theorem raw21_compact_checked_37 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup37=true := by decide +kernel
#print axioms raw21_compact_checked_37
end FullTurnCertificate
