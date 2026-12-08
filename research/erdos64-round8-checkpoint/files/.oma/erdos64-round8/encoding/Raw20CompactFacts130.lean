import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup130 : List (PooledRefinementJob 48) := [raw20CompactJob3081,raw20CompactJob3084,raw20CompactJob3087,raw20CompactJob3090]
theorem raw20_compact_checked_130 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup130=true := by decide +kernel
#print axioms raw20_compact_checked_130
end FullTurnCertificate
