import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup172 : List (PooledRefinementJob 51) := [raw21CompactJob4838,raw21CompactJob4851,raw21CompactJob4892,raw21CompactJob4907]
theorem raw21_compact_checked_172 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup172=true := by decide +kernel
#print axioms raw21_compact_checked_172
end FullTurnCertificate
