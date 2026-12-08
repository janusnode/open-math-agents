import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup195 : List (PooledRefinementJob 48) := [raw20CompactJob4545,raw20CompactJob4554,raw20CompactJob4563,raw20CompactJob4572]
theorem raw20_compact_checked_195 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup195=true := by decide +kernel
#print axioms raw20_compact_checked_195
end FullTurnCertificate
