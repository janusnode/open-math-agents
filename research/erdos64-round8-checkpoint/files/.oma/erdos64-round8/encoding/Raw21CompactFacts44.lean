import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup44 : List (PooledRefinementJob 51) := [raw21CompactJob198,raw21CompactJob199,raw21CompactJob200,raw21CompactJob201]
theorem raw21_compact_checked_44 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup44=true := by decide +kernel
#print axioms raw21_compact_checked_44
end FullTurnCertificate
