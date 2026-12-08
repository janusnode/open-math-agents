import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup43 : List (PooledRefinementJob 51) := [raw21CompactJob194,raw21CompactJob195,raw21CompactJob196,raw21CompactJob197]
theorem raw21_compact_checked_43 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup43=true := by decide +kernel
#print axioms raw21_compact_checked_43
end FullTurnCertificate
