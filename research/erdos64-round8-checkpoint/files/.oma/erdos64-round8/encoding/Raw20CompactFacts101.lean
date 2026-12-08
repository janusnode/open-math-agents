import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup101 : List (PooledRefinementJob 48) := [raw20CompactJob1738,raw20CompactJob1747,raw20CompactJob1756,raw20CompactJob1789]
theorem raw20_compact_checked_101 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup101=true := by decide +kernel
#print axioms raw20_compact_checked_101
end FullTurnCertificate
