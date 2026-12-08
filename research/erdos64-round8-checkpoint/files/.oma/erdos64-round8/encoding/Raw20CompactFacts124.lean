import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup124 : List (PooledRefinementJob 48) := [raw20CompactJob3009,raw20CompactJob3012,raw20CompactJob3015,raw20CompactJob3018]
theorem raw20_compact_checked_124 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup124=true := by decide +kernel
#print axioms raw20_compact_checked_124
end FullTurnCertificate
