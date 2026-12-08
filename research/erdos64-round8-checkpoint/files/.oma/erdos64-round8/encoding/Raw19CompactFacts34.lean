import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup34 : List (PooledRefinementJob 48) := [raw19CompactJob2497,raw19CompactJob2504,raw19CompactJob2513,raw19CompactJob2520]
theorem raw19_compact_checked_34 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup34=true := by decide +kernel
#print axioms raw19_compact_checked_34
end FullTurnCertificate
