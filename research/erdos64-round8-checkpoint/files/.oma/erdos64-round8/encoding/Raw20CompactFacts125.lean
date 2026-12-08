import Raw20CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20CompactGroup125 : List (PooledRefinementJob 48) := [raw20CompactJob3021,raw20CompactJob3024,raw20CompactJob3027,raw20CompactJob3030]
theorem raw20_compact_checked_125 :
    checkPooledRefinementJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords
      raw20ChunkPrune raw20CompactGroup125=true := by decide +kernel
#print axioms raw20_compact_checked_125
end FullTurnCertificate
