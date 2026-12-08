import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup146 : List (PooledRefinementJob 48) := [raw20CompactJob3541,raw20CompactJob3543,raw20CompactJob3545,raw20CompactJob3547]
theorem raw20_compact_checked_146 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup146=true := by decide +kernel
#print axioms raw20_compact_checked_146
end FullTurnCertificate
