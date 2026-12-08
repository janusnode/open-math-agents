import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup53 : List (PooledRefinementJob 48) := [raw19CompactJob4517,raw19CompactJob4543,raw19CompactJob4554,raw19CompactJob4571]
theorem raw19_compact_checked_53 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup53=true := by decide +kernel
#print axioms raw19_compact_checked_53
end FullTurnCertificate
