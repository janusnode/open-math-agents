import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup52 : List (PooledRefinementJob 51) := [raw21CompactJob230,raw21CompactJob231,raw21CompactJob232,raw21CompactJob233]
theorem raw21_compact_checked_52 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup52=true := by decide +kernel
#print axioms raw21_compact_checked_52
end FullTurnCertificate
