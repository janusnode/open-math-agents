import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup28 : List (PooledRefinementJob 48) := [raw19CompactJob2237,raw19CompactJob2246,raw19CompactJob2253,raw19CompactJob2262]
theorem raw19_compact_checked_28 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup28=true := by decide +kernel
#print axioms raw19_compact_checked_28
end FullTurnCertificate
