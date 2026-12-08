import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup42 : List (PooledRefinementJob 51) := [raw21CompactJob190,raw21CompactJob191,raw21CompactJob192,raw21CompactJob193]
theorem raw21_compact_checked_42 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup42=true := by decide +kernel
#print axioms raw21_compact_checked_42
end FullTurnCertificate
