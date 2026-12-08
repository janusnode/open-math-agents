import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup143 : List (PooledRefinementJob 48) := [raw20CompactJob3503,raw20CompactJob3506,raw20CompactJob3509,raw20CompactJob3512]
theorem raw20_compact_checked_143 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup143=true := by decide +kernel
#print axioms raw20_compact_checked_143
end FullTurnCertificate
