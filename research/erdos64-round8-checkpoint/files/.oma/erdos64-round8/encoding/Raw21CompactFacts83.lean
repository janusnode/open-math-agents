import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup83 : List (PooledRefinementJob 51) := [raw21CompactJob2332,raw21CompactJob2371,raw21CompactJob2422,raw21CompactJob2472]
theorem raw21_compact_checked_83 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup83=true := by decide +kernel
#print axioms raw21_compact_checked_83
end FullTurnCertificate
