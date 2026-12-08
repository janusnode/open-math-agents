import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup32 : List (PooledRefinementJob 51) := [raw14CompactJob1313,raw14CompactJob1329,raw14CompactJob1335,raw14CompactJob1341]
theorem raw14_compact_checked_32 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup32=true := by decide +kernel
#print axioms raw14_compact_checked_32
end FullTurnCertificate
