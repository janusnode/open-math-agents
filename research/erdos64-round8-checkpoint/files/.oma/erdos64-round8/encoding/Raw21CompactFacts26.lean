import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup26 : List (PooledRefinementJob 51) := [raw21CompactJob114,raw21CompactJob115,raw21CompactJob116,raw21CompactJob117]
theorem raw21_compact_checked_26 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup26=true := by decide +kernel
#print axioms raw21_compact_checked_26
end FullTurnCertificate
