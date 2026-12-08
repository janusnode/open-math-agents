import Raw19CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19CompactGroup33 : List (PooledRefinementJob 48) := [raw19CompactJob2465,raw19CompactJob2474,raw19CompactJob2481,raw19CompactJob2490]
theorem raw19_compact_checked_33 :
    checkPooledRefinementJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords
      raw19ChunkPrune raw19CompactGroup33=true := by decide +kernel
#print axioms raw19_compact_checked_33
end FullTurnCertificate
