import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup47 : List (PooledRefinementJob 51) := [raw21CompactJob210,raw21CompactJob211,raw21CompactJob212,raw21CompactJob213]
theorem raw21_compact_checked_47 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup47=true := by decide +kernel
#print axioms raw21_compact_checked_47
end FullTurnCertificate
