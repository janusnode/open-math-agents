import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup163 : List (PooledRefinementJob 48) := [raw20CompactJob3725,raw20CompactJob3728,raw20CompactJob3731,raw20CompactJob3734]
theorem raw20_compact_checked_163 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup163=true := by decide +kernel
#print axioms raw20_compact_checked_163
end FullTurnCertificate
