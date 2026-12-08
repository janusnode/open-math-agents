import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup67 : List (PooledRefinementJob 51) := [raw21CompactJob330,raw21CompactJob331,raw21CompactJob332,raw21CompactJob333]
theorem raw21_compact_checked_67 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup67=true := by decide +kernel
#print axioms raw21_compact_checked_67
end FullTurnCertificate
