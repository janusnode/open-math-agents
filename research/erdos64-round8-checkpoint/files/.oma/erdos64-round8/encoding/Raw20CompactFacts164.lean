import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup164 : List (PooledRefinementJob 48) := [raw20CompactJob3813,raw20CompactJob3892,raw20CompactJob3937,raw20CompactJob3940]
theorem raw20_compact_checked_164 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup164=true := by decide +kernel
#print axioms raw20_compact_checked_164
end FullTurnCertificate
