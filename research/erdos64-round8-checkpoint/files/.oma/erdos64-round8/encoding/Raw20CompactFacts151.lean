import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup151 : List (PooledRefinementJob 48) := [raw20CompactJob3590,raw20CompactJob3593,raw20CompactJob3596,raw20CompactJob3599]
theorem raw20_compact_checked_151 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup151=true := by decide +kernel
#print axioms raw20_compact_checked_151
end FullTurnCertificate
