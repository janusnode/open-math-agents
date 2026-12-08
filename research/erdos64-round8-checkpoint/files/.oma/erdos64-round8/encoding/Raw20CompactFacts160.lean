import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup160 : List (PooledRefinementJob 48) := [raw20CompactJob3689,raw20CompactJob3692,raw20CompactJob3695,raw20CompactJob3698]
theorem raw20_compact_checked_160 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup160=true := by decide +kernel
#print axioms raw20_compact_checked_160
end FullTurnCertificate
