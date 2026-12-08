import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup82 : List (PooledRefinementJob 51) := [raw21CompactJob2224,raw21CompactJob2245,raw21CompactJob2272,raw21CompactJob2289]
theorem raw21_compact_checked_82 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup82=true := by decide +kernel
#print axioms raw21_compact_checked_82
end FullTurnCertificate
