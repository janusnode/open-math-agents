import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup132 : List (PooledRefinementJob 48) := [raw20CompactJob3105,raw20CompactJob3108,raw20CompactJob3111,raw20CompactJob3114]
theorem raw20_compact_checked_132 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup132=true := by decide +kernel
#print axioms raw20_compact_checked_132
end FullTurnCertificate
