import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup65 : List (PooledRefinementJob 48) := [raw19CompactJob4989,raw19CompactJob4996,raw19CompactJob5003,raw19CompactJob5010]
theorem raw19_compact_checked_65 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup65=true := by decide +kernel
#print axioms raw19_compact_checked_65
end FullTurnCertificate
