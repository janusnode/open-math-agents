import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup63 : List (PooledRefinementJob 48) := [raw19CompactJob4903,raw19CompactJob4910,raw19CompactJob4917,raw19CompactJob4929]
theorem raw19_compact_checked_63 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup63=true := by decide +kernel
#print axioms raw19_compact_checked_63
end FullTurnCertificate
