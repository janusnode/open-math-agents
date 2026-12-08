import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup167 : List (PooledRefinementJob 48) := [raw20CompactJob3958,raw20CompactJob3960,raw20CompactJob3962,raw20CompactJob3965]
theorem raw20_compact_checked_167 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup167=true := by decide +kernel
#print axioms raw20_compact_checked_167
end FullTurnCertificate
