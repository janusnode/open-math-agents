import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup126 : List (PooledRefinementJob 48) := [raw20CompactJob3033,raw20CompactJob3036,raw20CompactJob3039,raw20CompactJob3042]
theorem raw20_compact_checked_126 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup126=true := by decide +kernel
#print axioms raw20_compact_checked_126
end FullTurnCertificate
