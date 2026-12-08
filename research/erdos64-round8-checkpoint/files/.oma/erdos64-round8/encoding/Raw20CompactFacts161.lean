import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup161 : List (PooledRefinementJob 48) := [raw20CompactJob3701,raw20CompactJob3704,raw20CompactJob3707,raw20CompactJob3710]
theorem raw20_compact_checked_161 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup161=true := by decide +kernel
#print axioms raw20_compact_checked_161
end FullTurnCertificate
