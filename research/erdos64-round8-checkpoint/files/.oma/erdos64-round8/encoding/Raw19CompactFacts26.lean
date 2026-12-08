import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup26 : List (PooledRefinementJob 48) := [raw19CompactJob2124,raw19CompactJob2151,raw19CompactJob2158,raw19CompactJob2167]
theorem raw19_compact_checked_26 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup26=true := by decide +kernel
#print axioms raw19_compact_checked_26
end FullTurnCertificate
