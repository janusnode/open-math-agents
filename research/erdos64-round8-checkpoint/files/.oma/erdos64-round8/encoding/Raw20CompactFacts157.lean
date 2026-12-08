import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup157 : List (PooledRefinementJob 48) := [raw20CompactJob3658,raw20CompactJob3660,raw20CompactJob3662,raw20CompactJob3664]
theorem raw20_compact_checked_157 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup157=true := by decide +kernel
#print axioms raw20_compact_checked_157
end FullTurnCertificate
