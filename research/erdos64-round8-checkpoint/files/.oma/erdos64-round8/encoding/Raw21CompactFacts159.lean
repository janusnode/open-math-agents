import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup159 : List (PooledRefinementJob 51) := [raw21CompactJob4531,raw21CompactJob4532,raw21CompactJob4533,raw21CompactJob4534]
theorem raw21_compact_checked_159 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup159=true := by decide +kernel
#print axioms raw21_compact_checked_159
end FullTurnCertificate
