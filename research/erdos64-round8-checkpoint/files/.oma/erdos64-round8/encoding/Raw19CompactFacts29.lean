import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup29 : List (PooledRefinementJob 48) := [raw19CompactJob2269,raw19CompactJob2293,raw19CompactJob2305,raw19CompactJob2314]
theorem raw19_compact_checked_29 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup29=true := by decide +kernel
#print axioms raw19_compact_checked_29
end FullTurnCertificate
