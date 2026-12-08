import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup25 : List (PooledRefinementJob 48) := [raw19CompactJob2070,raw19CompactJob2094,raw19CompactJob2106,raw19CompactJob2115]
theorem raw19_compact_checked_25 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup25=true := by decide +kernel
#print axioms raw19_compact_checked_25
end FullTurnCertificate
