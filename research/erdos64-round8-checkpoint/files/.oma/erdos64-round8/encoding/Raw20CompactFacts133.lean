import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup133 : List (PooledRefinementJob 48) := [raw20CompactJob3117,raw20CompactJob3120,raw20CompactJob3123,raw20CompactJob3126]
theorem raw20_compact_checked_133 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup133=true := by decide +kernel
#print axioms raw20_compact_checked_133
end FullTurnCertificate
