import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup36 : List (PooledRefinementJob 48) := [raw19CompactJob2584,raw19CompactJob2596,raw19CompactJob2603,raw19CompactJob2651]
theorem raw19_compact_checked_36 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup36=true := by decide +kernel
#print axioms raw19_compact_checked_36
end FullTurnCertificate
