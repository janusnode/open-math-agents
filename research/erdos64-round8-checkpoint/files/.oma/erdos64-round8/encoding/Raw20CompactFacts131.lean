import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup131 : List (PooledRefinementJob 48) := [raw20CompactJob3093,raw20CompactJob3096,raw20CompactJob3099,raw20CompactJob3102]
theorem raw20_compact_checked_131 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup131=true := by decide +kernel
#print axioms raw20_compact_checked_131
end FullTurnCertificate
