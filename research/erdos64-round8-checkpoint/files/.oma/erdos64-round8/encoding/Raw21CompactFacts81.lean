import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup81 : List (PooledRefinementJob 51) := [raw21CompactJob2100,raw21CompactJob2143,raw21CompactJob2170,raw21CompactJob2191]
theorem raw21_compact_checked_81 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup81=true := by decide +kernel
#print axioms raw21_compact_checked_81
end FullTurnCertificate
