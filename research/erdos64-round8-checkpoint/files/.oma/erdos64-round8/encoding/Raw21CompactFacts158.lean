import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup158 : List (PooledRefinementJob 51) := [raw21CompactJob4527,raw21CompactJob4528,raw21CompactJob4529,raw21CompactJob4530]
theorem raw21_compact_checked_158 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup158=true := by decide +kernel
#print axioms raw21_compact_checked_158
end FullTurnCertificate
