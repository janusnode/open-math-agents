import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup145 : List (PooledRefinementJob 48) := [raw20CompactJob3527,raw20CompactJob3530,raw20CompactJob3533,raw20CompactJob3538]
theorem raw20_compact_checked_145 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup145=true := by decide +kernel
#print axioms raw20_compact_checked_145
end FullTurnCertificate
