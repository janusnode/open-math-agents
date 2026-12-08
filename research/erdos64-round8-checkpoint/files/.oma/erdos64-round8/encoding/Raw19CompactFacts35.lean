import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup35 : List (PooledRefinementJob 48) := [raw19CompactJob2532,raw19CompactJob2546,raw19CompactJob2560,raw19CompactJob2572]
theorem raw19_compact_checked_35 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup35=true := by decide +kernel
#print axioms raw19_compact_checked_35
end FullTurnCertificate
