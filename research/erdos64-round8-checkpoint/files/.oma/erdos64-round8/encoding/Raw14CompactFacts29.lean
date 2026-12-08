import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup29 : List (PooledRefinementJob 51) := [raw14CompactJob1210,raw14CompactJob1215,raw14CompactJob1220,raw14CompactJob1225]
theorem raw14_compact_checked_29 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup29=true := by decide +kernel
#print axioms raw14_compact_checked_29
end FullTurnCertificate
