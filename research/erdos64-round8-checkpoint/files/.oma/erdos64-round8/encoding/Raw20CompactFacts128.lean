import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup128 : List (PooledRefinementJob 48) := [raw20CompactJob3057,raw20CompactJob3060,raw20CompactJob3063,raw20CompactJob3066]
theorem raw20_compact_checked_128 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup128=true := by decide +kernel
#print axioms raw20_compact_checked_128
end FullTurnCertificate
