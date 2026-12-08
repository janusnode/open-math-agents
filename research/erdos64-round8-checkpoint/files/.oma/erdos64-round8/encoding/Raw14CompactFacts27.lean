import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup27 : List (PooledRefinementJob 51) := [raw14CompactJob1170,raw14CompactJob1175,raw14CompactJob1180,raw14CompactJob1185]
theorem raw14_compact_checked_27 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup27=true := by decide +kernel
#print axioms raw14_compact_checked_27
end FullTurnCertificate
