import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup66 : List (PooledRefinementJob 51) := [raw21CompactJob326,raw21CompactJob327,raw21CompactJob328,raw21CompactJob329]
theorem raw21_compact_checked_66 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup66=true := by decide +kernel
#print axioms raw21_compact_checked_66
end FullTurnCertificate
