import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup15 : List (PooledRefinementJob 51) := [raw21CompactJob69,raw21CompactJob70,raw21CompactJob71,raw21CompactJob72]
theorem raw21_compact_checked_15 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup15=true := by decide +kernel
#print axioms raw21_compact_checked_15
end FullTurnCertificate
