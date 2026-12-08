import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup155 : List (PooledRefinementJob 51) := [raw21CompactJob4250,raw21CompactJob4281,raw21CompactJob4312,raw21CompactJob4325]
theorem raw21_compact_checked_155 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup155=true := by decide +kernel
#print axioms raw21_compact_checked_155
end FullTurnCertificate
